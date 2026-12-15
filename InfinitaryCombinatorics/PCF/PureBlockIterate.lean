import InfinitaryCombinatorics.PCF.PureBlockExit

/-!
# Excluding any finite run of contiguous ω-blocks

Only the ω-blocks met by the original sequence require a pp
calculation. At an empty block the exclusion is automatic.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {k : I → Cardinal.{u}}
  {U : Ideal I} {τ χ : Cardinal.{u}} {B : Cardinal.{u} → Set (I × ℕ)}

theorem HeightTrap.pure_iterate_exit
    (h : HeightTrap (rowArray k) (fun i n => (i,n+1)) U B τ)
    (hχ : ℵ₀ ≤ χ) (hk : ∀ i, ℵ₀ ≤ k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hr : τ.IsRegular) (hn : τ ∉ range (fun t => Order.succ (omegaStep (k t)))) (m : ℕ) :
    U.Eventually fun j => ∃ d : ℕ, ∀ n ≥ d, ∀ t,
      χ ≤ k t → finStep (k t) (n+1) ≤ τ → (j,n+1) ∈ B (finStep (k t) (n+1)) →
      omegaStep^[m] χ ≤ k t := by
  induction m with
  | zero => exact U.eventually_mono h.enter fun _ _ => ⟨0,fun _ _ _ ht _ _ => ht⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    let α := omegaStep^[m] χ
    have hα : ℵ₀ ≤ α := by
      have hinc : ∀ n : ℕ, ℵ₀ ≤ omegaStep^[n] χ := by
        intro n
        induction n with
        | zero => exact hχ
        | succ n h' =>
          rw [Function.iterate_succ_apply']
          exact h'.trans (lt_omegaStep _).le
      exact hinc m
    have hexit : U.Eventually fun j => ∃ d : ℕ, ∀ n ≥ d, ∀ t,
        finStep (k t) (n+1) ≤ τ → (j,n+1) ∈ B (finStep (k t) (n+1)) →
          omegaStep (k t) ≠ omegaStep α := by
      by_cases ex : ∃ s, omegaStep (k s) = omegaStep α
      · obtain ⟨s,hs⟩ := ex
        rw [← hs]
        exact h.pure_block_exit (omegaStep_singular (hk s)) (hw s) hr (fun e => hn ⟨s,e⟩)
      exact U.eventually_mono h.enter fun _ _ => ⟨0,fun _ _ t _ _ e => ex ⟨t,e⟩⟩
    apply U.eventually_mono (U.eventually_and ih hexit)
    rintro j ⟨⟨d,hd⟩,⟨d',hd'⟩⟩
    refine ⟨max d d',fun n hle t ht hv hb => le_of_not_gt fun hlt => ?_⟩
    have hm : α ≤ k t := hd n ((le_max_left _ _).trans hle) t ht hv hb
    exact hd' n ((le_max_right _ _).trans hle) t hv hb
      (le_antisymm (omegaStep_le hlt (omegaStep_singular hα)) (omegaStep_monotone hm))

end InfinitaryCombinatorics.PCF
