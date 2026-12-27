import Formalizations.MeetingMADNegative.BooleanRows

/-!
# Exact relative finite-alphabet Laver interface

Unlike ground slaloms, these are names in the actual intermediate
Boolean algebra. The statement has an arbitrary finite-alphabet name
and an arbitrary positive condition in the final algebra.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal BigOperators InfinitaryCombinatorics.Forcing

abbrev BoundedMenuAt (A : ℕ → Type) (h : ℕ → ℕ) (n : ℕ) :=
  {M : Finset (A n) // M.card ≤ h n}

def RelativeFiniteLaverAt {B C : Type}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (e : CompleteLatticeHom B C) (h : ℕ → ℕ) : Prop :=
  ∀ (A : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    (v : ∀ n, A n → C), PartitionName v →
      ∀ d : C, d ≠ ⊥ →
        ∃ q ≤ d, q ≠ ⊥ ∧ ∃ V : ∀ n, BoundedMenuAt A h n → B,
          PartitionName V ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ a M,
            a ∉ M.val → q ≤ (v n a ⊓ e (V n M))ᶜ

/-- For ground finite alphabets an ordinary ground slalom suffices.
This is useful for a fixed ground summable source: no relative tail
factorization theorem is needed if the whole forcing has this property. -/
def GroundFiniteLaverAt {C : Type} [CompleteBooleanAlgebra C] (h : ℕ → ℕ) : Prop :=
  ∀ (A : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    (v : ∀ n, A n → C), PartitionName v →
      ∀ d : C, d ≠ ⊥ →
        ∃ q ≤ d, q ≠ ⊥ ∧ ∃ M : ∀ n, BoundedMenuAt A h n,
          ∃ N : ℕ, ∀ n ≥ N, ∀ a, a ∉ (M n).val → q ≤ (v n a)ᶜ

theorem relativeFiniteLaver_of_ground {B C : Type}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (e : CompleteLatticeHom B C) {h : ℕ → ℕ}
    (hL : GroundFiniteLaverAt (C := C) h) : RelativeFiniteLaverAt e h := by
  classical
  intro A _ _ v hv d hd
  obtain ⟨q,hq,hnq,M,N,hM⟩ := hL A v hv d hd
  refine ⟨q,hq,hnq,checkName B M,check_partition M,N,?_⟩
  intro n hn a M' hnot
  by_cases he : M n = M'
  · subst M'
    simpa [checkName] using hM n hn a hnot
  · simp [checkName,he]

#print axioms relativeFiniteLaver_of_ground
end Formalizations.MeetingMADNegative
