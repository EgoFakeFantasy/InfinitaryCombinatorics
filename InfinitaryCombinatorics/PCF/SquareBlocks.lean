import InfinitaryCombinatorics.PCF.OmegaSquareClub

/-!
# Intermediate limit blocks below a regular ω² cap

No arithmetic hypotheses on the interval between the source and
the terminal value are used.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C : Set (Point δ)} {U : Ideal (Point δ)}

theorem le_iterate_omegaStep (χ : Cardinal.{u}) (n : ℕ) :
    χ ≤ omegaStep^[n] χ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_omegaStep _).le

theorem regular_below_square (ht : τ.IsRegular) (hω : ℵ₀ < τ)
    (hle : τ ≤ omegaSquareStep χ) : ∃ n : ℕ, τ ≤ omegaStep^[n] χ := by
  by_contra! hn
  let a (m : ULift.{u} ℕ) := omegaStep^[m.down] χ
  have hsup : (⨆ m, a m) < τ := iSup_lt_of_lt_cof_ord
    (by simpa only [mk_uLift,mk_nat,lift_aleph0,ht.cof_ord] using hω) (fun m => hn m.down)
  exact hle.not_gt (lt_of_le_of_lt (ciSup_le fun n =>
    le_ciSup (f := a) Cardinal.bddAbove_of_small (ULift.up n)) hsup)

theorem intermediate_omegaStep (hχ : χ < ξ) (hl : Order.IsSuccLimit ξ)
    (m : ℕ) (hm : ξ ≤ omegaStep^[m] χ) :
    ∃ l < m, ξ = omegaStep^[l+1] χ := by
  induction m with
  | zero => exact (hχ.not_ge hm).elim
  | succ m ih =>
    rcases le_or_gt ξ (omegaStep^[m] χ) with h|h
    · obtain ⟨l,hl',he⟩ := ih h
      exact ⟨l,Nat.lt_succ_of_lt hl',he⟩
    refine ⟨m,Nat.lt_succ_self _,le_antisymm hm ?_⟩
    rw [Function.iterate_succ_apply']
    apply ciSup_le
    intro n
    suffices h' : finStep (omegaStep^[m] χ) n < ξ from h'.le
    induction n with
    | zero => exact h
    | succ n ih => rw [finStep_succ]; exact hl.succ_lt ih

theorem omegaStep_cof_eq (hχ : ℵ₀ ≤ χ) :
    (omegaStep χ).ord.cof = ℵ₀ := by
  let b (i : ULift.{u} ℕ) := finStep χ (i.down+1)
  have hb : FactorLimit b (omegaStep χ) := by
    refine ⟨aleph0_pos.trans_le (hχ.trans (lt_omegaStep _).le),fun ν hν => ?_⟩
    obtain ⟨n,hn⟩ := below_omegaStep hν
    exact ⟨⟨n⟩,hn,finStep_lt_omegaStep _ _⟩
  have hs := (omegaStep_singular hχ).aleph0_le
  exact le_antisymm (by simpa only [mk_uLift,mk_nat,lift_aleph0] using hb.cof_le)
    (isRegular_cof (isSuccLimit_ord hs)).aleph0_le

end InfinitaryCombinatorics.PCF
