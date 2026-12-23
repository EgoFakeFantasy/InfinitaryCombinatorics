import Formalizations.UniversalNull.FreeDynamics

/-! Naturality in arbitrary injections of the finite position sets.
Here the forcing projections work for arbitrary index sets. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

abbrev RowBA (Z : Type u) [TopologicalSpace Z] (I : Type) := Completion (Rows Z I)

def allLabels (Z : Type u) [TopologicalSpace Z] : Label Z := ⟨univ,isClopen_univ⟩
def rowUnit (Z : Type u) [TopologicalSpace Z] [Nonempty Z] (I : Type) : Rows Z I :=
  ⟨fun _ => allLabels Z,fun _ => univ_nonempty⟩

def restrictRow (f : I ↪ J) (q : Rows Z J) : Rows Z I :=
  ⟨q.val ∘ f,fun i => q.property (f i)⟩

open Classical in
def replaceRow (f : I ↪ J) (p : Rows Z I) (q : Rows Z J) : Rows Z J :=
  ⟨fun j => if h : ∃ i, f i = j then p.val h.choose else q.val j,by
    intro j
    dsimp only
    split
    · exact p.property _
    exact q.property _⟩

theorem replaced (f : I ↪ J) (p : Rows Z I) (q : Rows Z J) (i : I) :
    (replaceRow f p q).val (f i) = p.val i := by
  have h : ∃ j, f j = f i := ⟨i,rfl⟩
  simp only [replaceRow,dite_eq_left h,f.injective h.choose_spec]

theorem retained (f : I ↪ J) (p : Rows Z I) (q : Rows Z J) {j : J} (h : j ∉ range f) :
    (replaceRow f p q).val j = q.val j := by
  simp only [replaceRow,dite_eq_right (show ¬∃ i, f i = j from h)]

theorem restrict_replace (f : I ↪ J) (p : Rows Z I) (q : Rows Z J) :
    restrictRow f (replaceRow f p q) = p := Subtype.ext (funext (replaced f p q))

variable [Nonempty Z]

def fillRow (f : I ↪ J) (p : Rows Z I) : Rows Z J := replaceRow f p (rowUnit Z J)

theorem fill_le (f : I ↪ J) (p : Rows Z I) (q : Rows Z J) :
    q ≤ fillRow f p ↔ restrictRow f q ≤ p := by
  constructor
  · intro h i
    change q.val (f i) ≤ p.val i
    rw [← replaced f p (rowUnit Z J) i]
    exact h _
  intro h j
  by_cases hj : j ∈ range f
  · obtain ⟨i,rfl⟩ := hj
    change q.val (f i) ≤ (replaceRow f p (rowUnit Z J)).val (f i)
    rw [replaced]
    exact h i
  change q.val j ≤ (replaceRow f p (rowUnit Z J)).val j
  rw [retained f p _ hj]
  exact subset_univ _

theorem row_projection (f : I ↪ J) : IsProjection (restrictRow (Z := Z) f) where
  mono _ _ h i := h (f i)
  dense p := ⟨fillRow f p,(restrict_replace _ _ _).le⟩
  lift q p hp := by
    refine ⟨replaceRow f p q,?_,(restrict_replace _ _ _).le⟩
    intro j
    by_cases hj : j ∈ range f
    · obtain ⟨i,rfl⟩ := hj
      change (replaceRow f p q).val (f i) ≤ q.val (f i)
      rw [replaced]
      exact hp i
    exact (retained f p q hj).le

def rowsMap (f : I ↪ J) : CompleteLatticeHom (RowBA Z I) (RowBA Z J) :=
  (row_projection f).embed

theorem rows_inj (f : I ↪ J) : Function.Injective (rowsMap (Z := Z) f) :=
  (row_projection f).injective

theorem rows_id (p : RowBA Z I) : rowsMap (Function.Embedding.refl I) p = p :=
  completion_ext fun _ => (row_projection (Function.Embedding.refl I)).cone_embed

theorem rows_comp (f : I ↪ J) (g : J ↪ K) :
    rowsMap (Z := Z) (f.trans g) = (rowsMap g).comp (rowsMap f) :=
  (row_projection f).embed_comp (row_projection g)

theorem rows_cone (f : I ↪ J) (p : Rows Z I) : rowsMap f (cone p) = cone (fillRow f p) := by
  apply le_antisymm
  · apply (cone_span _).2
    rintro _ ⟨le,q,rfl⟩
    have h : cone (restrictRow f q) ≤ cone p := (row_projection f).cone_embed.mp le
    apply cone_le_of_dense
    intro s hs
    have l := (cone_mono ((row_projection f).mono hs)).trans h
    obtain ⟨v,sv,vp⟩ := cone_compat.mp (show cone (restrictRow f s) ⊓ cone p ≠ ⊥ by
      rw [inf_eq_left.mpr l]; exact cone_pos _)
    obtain ⟨t,ts,tv⟩ := (row_projection f).lift s v sv
    exact ⟨t,ts,cone_mono ((fill_le f p t).mpr (tv.trans vp))⟩
  exact (row_projection f).cone_embed.mpr (cone_mono ((fill_le _ _ _).mp le_rfl))

def inLeft (I J : Type) : I ↪ I ⊕ J := ⟨Sum.inl,Sum.inl_injective⟩
def inRight (I J : Type) : J ↪ I ⊕ J := ⟨Sum.inr,Sum.inr_injective⟩

def sumRow (p : Rows Z I) (q : Rows Z J) : Rows Z (I ⊕ J) :=
  ⟨Sum.elim p.val q.val,fun i => by cases i with
    | inl t => exact p.property t
    | inr t => exact q.property t⟩

theorem sum_cone (p : Rows Z I) (q : Rows Z J) :
    rowsMap (inLeft I J) (cone p) ⊓ rowsMap (inRight I J) (cone q) = cone (sumRow p q) := by
  rw [rows_cone,rows_cone]
  refine le_antisymm (cone_pair ?_) (le_inf (cone_mono ((fill_le _ _ _).mpr le_rfl))
    (cone_mono ((fill_le _ _ _).mpr le_rfl)))
  intro v a b
  apply cone_mono
  rintro (i|j)
  · exact (fill_le _ _ _).mp a i
  exact (fill_le _ _ _).mp b j

theorem sum_free (Z : Type u) [TopologicalSpace Z] [Nonempty Z] (I J : Type) :
    FreeColumns (rowsMap (Z := Z) (inLeft I J)) (rowsMap (inRight I J)) := by
  refine ⟨rows_inj _,rows_inj _,?_,?_⟩
  · intro x y nx ny
    obtain ⟨_,⟨p,rfl⟩,px⟩ := cone_dense.2 _ nx
    obtain ⟨_,⟨q,rfl⟩,qy⟩ := cone_dense.2 _ ny
    intro no
    have l := inf_le_inf (OrderHomClass.mono (rowsMap (inLeft I J)) px)
      (OrderHomClass.mono (rowsMap (inRight I J)) qy)
    rw [sum_cone] at l
    exact cone_pos _ (bot_unique (l.trans_eq no))
  intro x nx
  obtain ⟨_,⟨p,rfl⟩,le⟩ := cone_dense.2 _ nx
  refine ⟨cone (restrictRow (inLeft I J) p),cone (restrictRow (inRight I J) p),?_⟩
  rw [sum_cone,show sumRow (restrictRow (inLeft I J) p) (restrictRow (inRight I J) p) = p by
    apply Subtype.ext; funext j; cases j <;> rfl]
  exact ⟨cone_pos _,le⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
