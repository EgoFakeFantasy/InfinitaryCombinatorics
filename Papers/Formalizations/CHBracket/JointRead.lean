import Formalizations.CHBracket.LinkFusion
import Formalizations.CHBracket.Subface
import Formalizations.CHBracket.Coordinates

/-!
# Joint reading at separated tail addresses

The level is exactly one more than the first disagreement. Both the
chosen level and the finite data used there are locally constant. No
decisions on the first-real diagonal are needed.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {C : Type}

def Joint (f : A Λ → Z → Z → C) : Prop :=
  ∀ g x y, x.1 ≠ y.1 → ∀ᶠ u : A Λ × Z × Z in 𝓝 (g,x,y), f u.1 u.2.1 u.2.2 = f g x y

omit [LinearOrder Λ] in
theorem Joint.reads {f : A Λ → Z → Z → C} (h : Joint f) (g) : Reads (f g) := by
  intro x y ne
  have k : {u : Z × Z | f g u.1 u.2 = f g x y} ∈ 𝓝 (x,y) :=
    ((continuous_const.prodMk continuous_id).tendsto (x,y)).eventually (h g x y ne)
  obtain ⟨U,hU,V,hV,l⟩ := mem_nhds_prod_iff.mp k
  obtain ⟨a,ha⟩ := Close.inside hU
  obtain ⟨b,hb⟩ := Close.inside hV
  exact ⟨max a b,fun x' y' u v w z => l (a := (x',y'))
    ⟨ha _ ((show Close _ _ _ from ⟨u,v⟩).shorten (le_max_left _ _)),
      hb _ ((show Close _ _ _ from ⟨w,z⟩).shorten (le_max_right _ _))⟩⟩

def depth (x y : X) : ℕ := if e : x ≠ y then (Agree.split e).choose + 1 else 0

theorem depth_of {x y : X} {n : ℕ} (e : Agree n x y) (l : x n ≠ y n) : depth x y = n+1 := by
  have ne : x ≠ y := fun h => l (congrFun h n)
  rw [depth,dite_eq_left ne]
  obtain ⟨u,v⟩ := (Agree.split ne).choose_spec
  exact congrArg Nat.succ (le_antisymm (le_of_not_gt fun h => l (u n h))
    (le_of_not_gt fun h => v (e _ h)))

theorem depth_flat {x y : X} (ne : x ≠ y) :
    ∀ᶠ z : X × X in 𝓝 (x,y), depth z.1 z.2 = depth x y := by
  obtain ⟨n,e,l⟩ := Agree.split ne
  filter_upwards [(continuous_fst.tendsto (x,y)).eventually (Agree.nhds x (n+1)),
    (continuous_snd.tendsto (x,y)).eventually (Agree.nhds y (n+1))] with z u v
  rw [depth_of e l]
  exact depth_of ((u.shorten (Nat.le_succ _)).symm.trans (e.trans (v.shorten (Nat.le_succ _))))
    (fun k => l ((u n (Nat.lt_succ_self _)).trans (k.trans (v n (Nat.lt_succ_self _)).symm)))

def pattern (U : Finset Λ) (n : ℕ) (g : A Λ) : Assignment U n := fun i => clip n (g i.val)

omit [LinearOrder Λ] in
theorem pattern_flat (U : Finset Λ) (n : ℕ) : Flat (pattern U n) :=
  fun x => (U.finite_toSet.eventually_all.mpr (fun i _ => digit_flat i n x)).mono
    fun _ e => funext fun i => e _ i.property

theorem pattern_fits (U : Finset Λ) (n : ℕ) (g : A Λ) : Fits U (full (pattern U n g)) g :=
  fun i h => by simp only [full,dite_eq_left h,pattern]

theorem Coordinates.pattern_view [OrderBot Λ] (K : Coordinates Λ) {U : Finset Λ}
    (h : ↑U ⊆ K.support) (n) (x : A Λ) :
    pattern U n (K.put default (K.view x)) = pattern U n x := by
  funext i
  exact congrArg _ (K.put_view _ _ (h i.property))

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]

namespace Record
variable {M} {V : C → M.SquareB} (d : M.Record V) (K : Coordinates M.Later)

def recorded : Set M.Later := ⋃ n, (↑(d.guard n) : Set M.Later)

theorem coords : ∃ W : Set M.Later, W.Countable ∧ W.Nonempty ∧ ⊥ ∉ W ∧
    ∀ n, ↑(d.guard n) ⊆ insert (⊥ : M.Later) W := by
  refine ⟨d.recorded \ {⊥},((countable_iUnion fun n => (d.guard n).countable_toSet).mono sdiff_subset),
    ?_,fun e => e.2 (mem_singleton _),fun n i hi => ?_⟩
  · obtain ⟨i,ne,h⟩ := d.second
    exact ⟨i,mem_iUnion.mpr ⟨0,h⟩,mt mem_singleton_iff.mp ne⟩
  by_cases e : i = ⊥
  · exact Or.inl e
  exact Or.inr ⟨mem_iUnion.mpr ⟨n,hi⟩,mt mem_singleton_iff.mp e⟩

variable [Nonempty C]

def answer (n : ℕ) (a : Assignment (d.base n) n) (b c : Assignment (d.guard n) n) : C :=
  if l : Apart b c then (d.decides n a b c l).choose else Classical.arbitrary C

def readAt (n : ℕ) (g : A (Stage κ)) (x y : Z) :=
  d.answer n (pattern (d.base n) n g) (pattern (d.guard n) n (K.put default x))
    (pattern (d.guard n) n (K.put default y))

def color (g : A (Stage κ)) (x y : Z) := d.readAt K (depth x.1 y.1) g x y

theorem joint : Joint (d.color K) := by
  intro g x y ne
  let n := depth x.1 y.1
  let z := (g,x,y)
  have a : Flat (fun u : A (Stage κ) × Z × Z => pattern (d.base n) n u.1) :=
    (pattern_flat _ _).comp continuous_fst
  have b : Flat (fun u : A (Stage κ) × Z × Z =>
      pattern (d.guard n) n (K.put default u.2.1)) :=
    (pattern_flat _ _).comp (K.put_cont continuous_const continuous_snd.fst)
  have c : Flat (fun u : A (Stage κ) × Z × Z =>
      pattern (d.guard n) n (K.put default u.2.2)) :=
    (pattern_flat _ _).comp (K.put_cont continuous_const continuous_snd.snd)
  have h : Continuous (fun u : A (Stage κ) × Z × Z => (u.2.1.1,u.2.2.1)) :=
    continuous_snd.fst.fst.prodMk continuous_snd.snd.fst
  filter_upwards [(h.tendsto z).eventually (depth_flat ne),a z,b z,c z] with w e r s t
  unfold color
  rw [show depth w.2.1.1 w.2.2.1 = n from e]
  exact (congrFun (congrArg₂ (d.answer n) r s) _).trans (congrArg _ t)

theorem uses (inc : ∀ n, ↑(d.guard n) ⊆ K.support)
    (g : A (Stage κ)) (x y : A M.Later) (ne : (K.view x).1 ≠ (K.view y).1) :
    ∃ n, cone (d.root.duo (pattern (d.base n) n g) (pattern (d.guard n) n x)
      (pattern (d.guard n) n y)) ≤ V (d.color K g (K.view x) (K.view y)) := by
  obtain ⟨m,h,l⟩ := Agree.split ne
  let n := m+1
  have diff : Apart (pattern (d.guard n) n x) (pattern (d.guard n) n y) :=
    ⟨d.first n,fun e => l (congrFun e ⟨m,Nat.lt_succ_self _⟩)⟩
  refine ⟨n,?_⟩
  rw [color,depth_of h l,readAt,K.pattern_view (inc n),K.pattern_view (inc n),
    answer,dite_eq_left diff]
  exact (d.decides n _ _ _ diff).choose_spec

end Record
end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
