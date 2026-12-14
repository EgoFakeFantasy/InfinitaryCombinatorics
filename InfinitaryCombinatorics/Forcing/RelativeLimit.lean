import InfinitaryCombinatorics.Forcing.RelativeBasis
import InfinitaryCombinatorics.Forcing.StageReading

/-! Passing relative goodness through a dense limit. At a short
cofinality use a response approximation at each cofinal stage. At
countably directed limits ccc reads a whole name in one stage. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {A B : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
  {D E : ℕ → Type} {R : ∀ n, D n → E n → Prop} {θ : Cardinal}
  {J : Type} {S : J → Type} [∀ j, CompleteBooleanAlgebra (S j)]
  {inc : ∀ j, CompleteLatticeHom (S j) B}
  {base : ∀ j, CompleteLatticeHom A (S j)} {e : CompleteLatticeHom A B}

theorem RelativeGood.short_limit [Nontrivial B] [Nonempty J] (reg : θ.IsRegular)
    (small : #J < θ) (dense : DenseStages inc)
    (comm : ∀ j, (inc j).comp (base j) = e) (h : ∀ j, RelativeGood R θ (base j)) :
    RelativeGood R θ e := by
  intro v hv
  choose w hw l using fun j => hv.below (e := inc j) ⊤
  choose H hn hs ok test using fun j => h j _ (hw j)
  obtain ⟨j⟩ := ‹Nonempty J›
  refine ⟨⋃ i, H i,(hn j).mono (subset_iUnion _ _),
    (card_iUnion_lt_iff_forall_of_isRegular reg small).mpr hs,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact ok i y hi
  intro x hx
  let z := ⨆ y ∈ ⋃ i, H i, tailValue R x y
  refine iSup_le fun k => ?_
  change _ ≤ e z
  rw [← compl_compl (e z),le_compl_iff_disjoint_right,disjoint_iff]
  by_contra nonzero
  obtain ⟨i,a,nz,hit⟩ := dense _ nonzero
  have le : a ⊓ project (inc i) ⊤ ≤ tailValue R (liftName (base i) x) (w i) := by
    apply pull_clause (k := k) (l i)
    rw [inf_top_eq]
    rw [← comm i] at hit
    exact hit.trans inf_le_left
  have bound : a ⊓ project (inc i) ⊤ ≤ base i z :=
    le.trans ((test i x hx).trans (OrderHomClass.mono _ (iSup_le fun y => iSup_le fun hy =>
      le_iSup_of_le y (le_iSup_of_le (mem_iUnion_of_mem i hy) le_rfl))))
  have u : inc i a ≤ e z := by
    rw [← comm i]
    refine le_trans ?_ (OrderHomClass.mono (inc i) bound)
    rw [map_inf]
    exact le_inf le_rfl (le_top.trans (le_map_project _ _))
  exact nz (bot_unique ((le_inf u (hit.trans inf_le_right)).trans inf_compl_eq_bot.le))

theorem RelativeGood.directed_limit (inj : ∀ j, Function.Injective (inc j))
    (dense : DenseStages inc) (dir : CountablyDirectedStages inc) (cc : ChainCondition ℵ₁ B)
    (comm : ∀ j, (inc j).comp (base j) = e) (h : ∀ j, RelativeGood R θ (base j)) :
    RelativeGood R θ e := by
  intro v hv
  obtain ⟨j,w,hw,eq⟩ := dense.read_name dir cc inj hv
  obtain ⟨H,hn,hs,ok,test⟩ := h j w hw
  refine ⟨H,hn,hs,ok,fun x hx => ?_⟩
  have same : v = liftName (inc j) w := funext fun n => funext fun a => (eq n a).symm
  rw [same,← comm j]
  exact (lift_tail (R := R) (inc j) (liftName (base j) x) w).le.trans
    (OrderHomClass.mono _ (test x hx))


end InfinitaryCombinatorics.Forcing
