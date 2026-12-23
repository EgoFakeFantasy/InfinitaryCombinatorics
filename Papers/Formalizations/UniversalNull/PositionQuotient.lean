import Formalizations.UniversalNull.RowProbability

/-! Every injection of positions has a strict quotient. The unused
positions are given by the actual complement of the range. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

def unused (f : I ↪ J) : (↥((range f)ᶜ : Set J)) ↪ J := Function.Embedding.subtype _

variable [Nonempty Z] (f : I ↪ J)

theorem rows_unused (p : Rows Z J) :
    rowsMap f (cone (restrictRow f p)) ⊓
      rowsMap (unused f) (cone (restrictRow (unused f) p)) = cone p := by
  rw [rows_cone,rows_cone]
  refine le_antisymm (cone_pair ?_) (le_inf (cone_mono ((fill_le _ _ _).mpr le_rfl))
    (cone_mono ((fill_le _ _ _).mpr le_rfl)))
  intro q a b
  apply cone_mono
  intro j
  by_cases h : j ∈ range f
  · obtain ⟨i,rfl⟩ := h
    exact (fill_le _ _ _).mp a i
  exact (fill_le _ _ _).mp b ⟨j,h⟩

theorem unused_free : FreeColumns (rowsMap (Z := Z) f) (rowsMap (unused f)) := by
  refine ⟨rows_inj _,rows_inj _,?_,?_⟩
  · intro x y nx ny
    obtain ⟨_,⟨p,rfl⟩,a⟩ := cone_dense.2 _ nx
    obtain ⟨_,⟨q,rfl⟩,b⟩ := cone_dense.2 _ ny
    let t := replaceRow f p (fillRow (unused f) q)
    have h : restrictRow (unused f) t = q := by
      apply Subtype.ext
      funext j
      change (replaceRow f p (fillRow (unused f) q)).val j.val = q.val j
      rw [retained f p _ j.property]
      exact replaced (unused f) q (rowUnit Z J) j
    have l : cone t ≤ rowsMap f x :=
      (row_projection f).cone_embed.mpr ((congrArg cone (restrict_replace f p _)).le.trans a)
    have r : cone t ≤ rowsMap (unused f) y :=
      (row_projection (unused f)).cone_embed.mpr ((congrArg cone h).le.trans b)
    exact fun no => cone_pos _ (bot_unique ((le_inf l r).trans_eq no))
  intro x nx
  obtain ⟨_,⟨p,rfl⟩,le⟩ := cone_dense.2 _ nx
  refine ⟨cone (restrictRow f p),cone (restrictRow (unused f) p),?_⟩
  rw [rows_unused]
  exact ⟨cone_pos _,le⟩

def remaining (f : I ↪ J) := (labelCol Z J).comp (rowsMap (unused f))

theorem mount_unused (t : Mounted Z J) :
    mountMap f (cone (restrictMount f t)) ⊓
      remaining f (cone (restrictRow (unused f) t.2)) = cone t := by
  rw [← mount_cone (restrictMount f t),InfHomClass.map_inf,mount_ground,mount_label]
  change groundCol Z J (cone t.1) ⊓ labelCol Z J (rowsMap f (cone (restrictRow f t.2))) ⊓
    labelCol Z J (rowsMap (unused f) (cone (restrictRow (unused f) t.2))) = _
  rw [inf_assoc,← InfHomClass.map_inf,rows_unused]
  exact mount_cone t

theorem positions_free : FreeColumns (mountMap (Z := Z) f) (remaining f) := by
  refine ⟨mount_inj f,(mounted_free Z J).injR.comp (rows_inj _),?_,?_⟩
  · intro x y nx ny
    obtain ⟨a,t,n,le⟩ := (mounted_free Z I).dense _ nx
    obtain ⟨na,nt⟩ := not_or.mp (mt ((mounted_free Z I).zero a t).mpr n)
    intro no
    have m := bot_unique ((inf_le_inf (OrderHomClass.mono (mountMap f) le) (le_refl (remaining f y))).trans_eq no)
    rw [InfHomClass.map_inf,mount_ground,mount_label,inf_assoc] at m
    change groundCol Z J a ⊓ (labelCol Z J (rowsMap f t) ⊓
      labelCol Z J (rowsMap (unused f) y)) = ⊥ at m
    rw [← InfHomClass.map_inf] at m
    exact (mounted_free Z J).independent a _ na ((unused_free f).independent t y nt ny) m
  intro x nx
  obtain ⟨_,⟨p,rfl⟩,le⟩ := cone_dense.2 _ nx
  refine ⟨cone (restrictMount f p),cone (restrictRow (unused f) p.2),?_⟩
  rw [mount_unused]
  exact ⟨cone_pos _,le⟩

variable {T : Type u} [CompleteBooleanAlgebra T] [Nonempty (Point T)]
    {p : T → ℝ≥0∞}

theorem positions_quotient [Fintype J] (hp : Charge p) (pos : ∀ t, t ≠ ⊥ → 0 < p t) :
    ∃ q, StrictName (project (mountMap (Z := Point T) f)) q := by
  classical
  obtain ⟨v,h,k⟩ := row_probability hp pos (↥((range f)ᶜ : Set J))
  obtain ⟨q,a,_⟩ := (positions_free (Z := Point T) f).quotient h k
  exact ⟨q,a⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
