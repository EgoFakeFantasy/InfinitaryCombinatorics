import Formalizations.CHBracket.PowerSource

/-!
# Decisions and difference witnesses for representatives

The truth sets for membership and inclusion belong to the source.
An internal choice of differences detects failure of inclusion.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower
variable {W : World} {n m : ℕ}

namespace Source
variable (S : Source κ)
open DefRel

def pred (a b : S.T) : Prop := ∀ᶠ i in S.U, (a.f i).val ∈ (b.f i).val

theorem membership (a b : S.T) : S.pred a b ∨ ∀ᶠ i in S.U, (a.f i).val ∉ (b.f i).val := by
  refine S.decisions ((a.definable S.k).mem (b.definable S.k))
    (fun i => (a.f i).val ∈ (b.f i).val) ?_
  intro i
  change (a.atIndex (input S.k i)).val ∈ (b.atIndex (input S.k i)).val ↔ _
  rw [Rep.at_input,Rep.at_input]

theorem splitting (a b : S.T) :
    (∀ᶠ i in S.U, (a.f i).val ⊆ (b.f i).val) ∨
      ∀ᶠ i in S.U, ¬ (a.f i).val ⊆ (b.f i).val := by
  refine S.decisions ((a.definable S.k).subset (b.definable S.k))
    (fun i => (a.f i).val ⊆ (b.f i).val) ?_
  intro i
  change (∀ y : Val S.W, y.val ∈ (a.atIndex (input S.k i)).val →
    y.val ∈ (b.atIndex (input S.k i)).val) ↔ _
  rw [Rep.at_input,Rep.at_input]
  exact ⟨fun h _ u => h ⟨_,World.down (a.f i).property u⟩ u,fun h _ u => h u⟩

theorem separates {a b : S.T} (e : ∀ᶠ i in S.U, ¬ (a.f i).val ⊆ (b.f i).val) :
    ∃ z, S.pred z a ∧ ¬ S.pred z b := by
  have p := (DefFun.var 0).mem ((a.definable S.k).pull Fin.succ)
  have q := (DefFun.var 0).mem ((b.definable S.k).pull Fin.succ)
  obtain ⟨z,t⟩ := (p.both q.neg).choose S.k S.orders
  have spec (i) : (∃ y : Val S.W, y.val ∈ (a.f i).val ∧ y.val ∉ (b.f i).val) →
      (z.f i).val ∈ (a.f i).val ∧ (z.f i).val ∉ (b.f i).val := by
    have l := t i
    change (∃ y : Val S.W, y.val ∈ (a.atIndex (input S.k i)).val ∧
      y.val ∉ (b.atIndex (input S.k i)).val) → (z.f i).val ∈ (a.atIndex (input S.k i)).val ∧
      (z.f i).val ∉ (b.atIndex (input S.k i)).val at l
    rwa [Rep.at_input,Rep.at_input] at l
  have sub (i) (h : ¬ (a.f i).val ⊆ (b.f i).val) :
      ∃ y : Val S.W, y.val ∈ (a.f i).val ∧ y.val ∉ (b.f i).val := by
    by_contra n
    exact h (fun _ m => Classical.byContradiction fun u => n ⟨⟨_,World.down (a.f i).property m⟩,m,u⟩)
  have u := e.mono fun i h => spec i (sub i h)
  refine ⟨z,u.mono (fun _ d => d.1),fun w => ?_⟩
  obtain ⟨_,⟨_,no⟩,yes⟩ := (u.and w).exists
  exact no yes

end Source

end InternalPower

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
