import InfinitaryCombinatorics.Forcing.FrechetKnaster
import InfinitaryCombinatorics.Forcing.Preservation

/-! The chain condition used to keep the regular threshold and the
cardinality of a strongly unbounded family. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {P : Type u} [Preorder P] {κ : Cardinal.{u}}

theorem FrechetKnaster.completion (h : FrechetKnaster κ P) (inf : ℵ₀ ≤ κ) :
    ChainCondition κ (Completion P) := by
  intro A nz anti
  choose p le using fun a : A => show ∃ p, cone p ≤ a.val from by
    obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ (nz _ a.property)
    exact ⟨p,l⟩
  have avoid (a b : A) (ne : a ≠ b) : ¬ Compatible (p a) (p b) :=
    fun cmp => cone_compat.mpr cmp (bot_unique ((inf_le_inf (le a) (le b)).trans_eq
      (anti a.property b.property (fun e => ne (Subtype.ext e)))))
  have inj : Function.Injective p := fun a b e => Classical.byContradiction fun n =>
    avoid a b n ⟨_,le_rfl,e.le⟩
  by_contra! big
  obtain ⟨F,sub,size,link⟩ := h.linked_subset (A := range p) inf
    (big.trans (mk_le_of_injective (f := rangeFactorization p)
      (fun _ _ e => inj (congrArg Subtype.val e))))
  have one : F.Subsingleton := by
    intro x hx y hy
    obtain ⟨a,rfl⟩ := sub hx
    obtain ⟨b,rfl⟩ := sub hy
    exact Classical.byContradiction (fun n => avoid a b (fun e => n (congrArg p e)) (link hx hy n))
  exact one.finite.lt_aleph0.not_ge (inf.trans_eq size.symm)


end InfinitaryCombinatorics.Forcing
