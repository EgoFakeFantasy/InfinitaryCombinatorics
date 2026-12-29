import InfinitaryCombinatorics.MAD.AdaptiveLimits
import InfinitaryCombinatorics.MAD.HistoryFactors

/-!
# Positive convergent restrictions in small products

Coordinates can independently use countable ultrafilter approximation
or finite-set selection. Empty coordinate sets and unused stages are
allowed. The size condition concerns the factors, not the size of the
family adjoined to the ideal.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)}
    {B : Type} {X : B → Type} [∀ b, TopologicalSpace (X b)]
    [∀ b, T1Space (X b)] [∀ b, CompactSpace (X b)]

private theorem product_questions {I : Type} [LinearOrder I] (size : #B ≤ #I)
    (ha : ADMod J A) (hj : Admissible J)
    (valid : ∀ b, CountableUltraApprox (X b) ∨ CountableFUFin (X b))
    (u : ℕ → ∀ b, X b) :
    ∃ D : SetQuestions I, (∀ i h, EscapesExtensions J A (D i h)) ∧
      ∀ f : I → Set ℕ, (∀ i, f i ∈ D i (fun j => f j.val)) →
        ∀ S : Set ℕ, (∀ i, AlmostSubset S (f i)) → ∃ x, S ∈ convergenceClass u x := by
  obtain ⟨e⟩ : Nonempty (B ↪ I) := size
  let D : SetQuestions I := fun i _ =>
    {s | ∀ b, e b = i → ∃ x, s ∈ convergenceClass (fun n => u n b) x}
  refine ⟨D,?_,?_⟩
  · intro i h K le hf proper
    by_cases hit : ∃ b, e b = i
    · obtain ⟨b,rfl⟩ := hit
      obtain ⟨s,mem,pos⟩ := ha.escapes_convergence hj (valid b)
        (fun n => u n b) K le hf proper
      refine ⟨s,?_,pos⟩
      intro c eq
      obtain rfl := e.injective eq
      exact mem
    exact ⟨univ,fun b eq => (hit ⟨b,eq⟩).elim,proper⟩
  intro f mem S below
  choose x conv using fun b =>
    (show ∃ x, f (e b) ∈ convergenceClass (fun n => u n b) x from mem (e b) b rfl)
  exact ⟨x,History.convergenceClass_pi.mpr fun b =>
    convergenceClass_down (conv b) (below (e b))⟩

theorem ADMod.positive_product_limit_of_lt_p (ha : ADMod J A) (hj : Admissible J)
    (hf : FSigma J) {Y : Set ℕ} (hy : Positive (generatedMod J A) Y)
    (size : #B < pseudoIntersectionNumber)
    (valid : ∀ b, CountableUltraApprox (X b) ∨ CountableFUFin (X b))
    (u : ℕ → ∀ b, X b) :
    ∃ S ⊆ Y, Positive (generatedMod J A) S ∧ ∃ x, S ∈ convergenceClass u x := by
  let I := (#B).ord.ToType
  have eq : #I = #B := mk_ord_toType _
  obtain ⟨D,ok,limit⟩ := product_questions (I := I) eq.ge ha hj valid u
  obtain ⟨f,mem,S,sub,pos,below⟩ := ha.select_extensions_of_lt_p hj hf hy
    (eq.trans_lt size) D ok
  exact ⟨S,sub,pos,limit f mem S below⟩

theorem OrthogonalSelection.product_limit {I : Type} [LinearOrder I]
    (sel : OrthogonalSelection J A I) (ha : ADMod J A) (hj : Admissible J)
    (size : #B ≤ #I) (valid : ∀ b, CountableUltraApprox (X b) ∨ CountableFUFin (X b))
    (u : ℕ → ∀ b, X b) :
    ∃ S : Set ℕ, Positive J S ∧ (∀ a ∈ A, (S ∩ a).Finite) ∧
      ∃ x, S ∈ convergenceClass u x := by
  obtain ⟨D,ok,limit⟩ := product_questions size ha hj valid u
  obtain ⟨f,mem,S,pos,thin,below⟩ := sel.run hj D ok
  exact ⟨S,pos,thin,limit f mem S below⟩

end InfinitaryCombinatorics.MADTheory
