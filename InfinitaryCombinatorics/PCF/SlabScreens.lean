import InfinitaryCombinatorics.PCF.GraphSlab

/-!
# From all height graphs to a pointwise screen

For a given law the test quantifies over all functions, so that a
single failing coordinate in each fibre of a positive set would
already give a failing graph. This step does not require an
intersection of countably many large sets.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I A : Type u} {U : Ideal I} {g : I → ℕ} {χ τ : Cardinal.{u}}
  {B : Cardinal.{u} → Set A} {P : I → Cardinal.{u} → Prop}

theorem above_graphs_eventually {D : I → ℕ → Prop}
    (h : ∀ f : I → ℕ, (U.Eventually fun j => g j < f j) →
      U.Eventually fun j => D j (f j)) :
    U.Eventually fun j => ∀ n > g j, D j n := by
  classical
  have hs (j) : ∃ n > g j, D j n → ∀ m > g j, D j m := by
    by_cases h' : ∀ n > g j, D j n
    · exact ⟨_,Nat.lt_succ_self _,fun _ => h'⟩
    push Not at h'
    obtain ⟨n,hn,hd⟩ := h'
    exact ⟨n,hn,fun hh => (hd hh).elim⟩
  choose f hf hd using hs
  exact U.eventually_mono (h f (U.eventually_of_forall hf)) hd

/-- The pointwise test only pays for values strictly above the cut.
Strictness of the lower bound comes from a separate argument on the
actual cofinal support, not from the definition of the screen. -/
def LabelScreen (B : Cardinal.{u} → Set A) (χ τ : Cardinal.{u}) (x : A) : Prop :=
  x ∈ B τ ∧ ∀ ν, χ < ν → ν < τ → x ∉ B ν

theorem eventually_below_finStep (h : ∀ ν < τ, U.Eventually fun j => P j ν) (m : ℕ) :
    U.Eventually fun j => ∀ n < m, finStep χ (n+1) < τ → P j (finStep χ (n+1)) := by
  induction m with
  | zero => exact U.eventually_of_forall fun _ _ hn => (Nat.not_lt_zero _ hn).elim
  | succ m ih =>
    have he : U.Eventually fun j => finStep χ (m+1) < τ → P j (finStep χ (m+1)) := by
      by_cases h' : finStep χ (m+1) < τ
      · exact U.eventually_mono (h _ h') fun _ hj _ => hj
      exact U.eventually_of_forall fun _ hn => (h' hn).elim
    refine U.eventually_mono (U.eventually_and ih he) ?_
    intro j hj n hn hlt
    rcases (Nat.lt_succ_iff.mp hn).eq_or_lt with rfl|hs
    · exact hj.2 hlt
    exact hj.1 n hs hlt

end InfinitaryCombinatorics.PCF
