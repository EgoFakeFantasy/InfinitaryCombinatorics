import InfinitaryCombinatorics.PCF.SpectralFiniteClipping

/-!
# Discounts on individual tests

The list of labels ignored in accounting may change from test to test:
an entire row already confined to the test makes no exterior contribution.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ ν θ : Cardinal.{u}} {G : X → Set I} {Λ : Set Cardinal.{u}}

/-- Ignore labels with entire rows already inside the test, in addition
to a common list on which only a load bound has been specified. -/
theorem spectralExcess.discount (hr : ∀ i, (a i).IsRegular)
    (inj : Function.Injective b)
    (low : ∀ i, #{x // b x ∈ Λ ∧ i ∈ G x} < a i)
    {S : Set I} {P : Set Cardinal.{u}}
    (paid : ∀ x, b x ∈ P → OnSupport a S (b x) → G x ⊆ S)
    (size : #(freshSpectrum a (Λ ∪ P) S) ≤ lift.{u+1} θ) :
    spectralExcess a b G S ⊆ {i | a i ≤ θ} := by
  classical
  let B (x : X) := if OnSupport a S (b x) then G x \ S else ∅
  have cap (i : I) : #{x // b x ∈ Λ ∪ P ∧ i ∈ B x} < a i := by
    refine lt_of_le_of_lt (mk_le_mk_of_subset (fun x h => ?_)) (low i)
    change b x ∈ Λ ∪ P ∧ i ∈ B x at h
    unfold B at h
    split at h
    · rename_i test
      exact ⟨h.1.resolve_right (fun p => h.2.2 (paid x p test h.2.1)),h.2.1⟩
    exact (notMem_empty _ h.2).elim
  intro i hi
  apply spectralExcess.prefix hr inj cap size
  refine ⟨hi.1,hi.2.trans (mk_le_mk_of_subset ?_)⟩
  intro x hx
  refine ⟨hx.1,?_⟩
  rw [show B x = G x \ S from if_pos hx.1]
  exact ⟨hx.2,hi.1⟩

/-- A list of credited tests per actual label. Membership here does
not itself claim support: only tests that really see the label matter. -/
def FiniteCredits (P : Cardinal.{u} → Set Cardinal.{u}) : Prop :=
  ∀ ξ : Cardinal.{u}, {θ | ξ ∈ P θ}.Finite

end InfinitaryCombinatorics.PCF
