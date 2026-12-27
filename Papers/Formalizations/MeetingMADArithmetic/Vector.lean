import Formalizations.MeetingMADArithmetic.Affine
import Mathlib.Tactic

namespace Formalizations.MeetingMADArithmetic

open Set
open scoped BigOperators

/-- Bounded affine dissociation makes every additive parallelogram of
represented integers an actual coefficient parallelogram. -/
theorem rep_parallelogram {H : Finset ℤ} {L : ℕ} {a b c d : ℤ}
    (hH : Independent H (4 * cost L))
    (ra : Rep H L a) (rb : Rep H L b) (rc : Rep H L c) (rd : Rep H L d)
    (heq : a + b = c + d) : ∀ z ∈ H,
      ra.coeff z + rb.coeff z = rc.coeff z + rd.coeff z := by
  let v : ℤ → ℤ := fun z => ra.coeff z + rb.coeff z - rc.coeff z - rd.coeff z
  have hsum : ∑ z ∈ H, v z = 0 := by
    simp only [v, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ra.sumCoeff, rb.sumCoeff, rc.sumCoeff, rd.sumCoeff]
    ring
  have heval : (∑ z ∈ H, v z * z) = 0 := by
    simp only [v, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ra.evalCoeff, rb.evalCoeff, rc.evalCoeff, rd.evalCoeff]
    nlinarith only [congrArg (fun t : ℤ => (denom L : ℤ)*t) heq]
  have hcost : (∑ z ∈ H, (v z).natAbs) ≤ 4 * cost L := by
    have hh : ∀ z ∈ H, (v z).natAbs ≤
      (ra.coeff z).natAbs + (rb.coeff z).natAbs + (rc.coeff z).natAbs + (rd.coeff z).natAbs := by
      intro z hz
      dsimp [v]
      calc
        _ ≤ (ra.coeff z + rb.coeff z - rc.coeff z).natAbs + (rd.coeff z).natAbs :=
          Int.natAbs_sub_le _ _
        _ ≤ ((ra.coeff z + rb.coeff z).natAbs + (rc.coeff z).natAbs) + (rd.coeff z).natAbs :=
          Nat.add_le_add_right (Int.natAbs_sub_le _ _) _
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _
    calc
      _ ≤ ∑ z ∈ H, ((ra.coeff z).natAbs + (rb.coeff z).natAbs +
          (rc.coeff z).natAbs + (rd.coeff z).natAbs) := Finset.sum_le_sum hh
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib]
        have h1 := ra.costCoeff
        have h2 := rb.costCoeff
        have h3 := rc.costCoeff
        have h4 := rd.costCoeff
        omega
  intro z hz
  have hzero := hH v hsum hcost heval z hz
  dsimp [v] at hzero
  omega

theorem rep_difference_cost {H : Finset ℤ} {L : ℕ} {a b : ℤ}
    (ra : Rep H L a) (rb : Rep H L b) :
    (∑ z ∈ H, (ra.coeff z - rb.coeff z).natAbs) ≤ 2 * cost L := by
  calc
    _ ≤ ∑ z ∈ H, ((ra.coeff z).natAbs + (rb.coeff z).natAbs) :=
      Finset.sum_le_sum (fun z hz => Int.natAbs_sub_le _ _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      have h1 := ra.costCoeff
      have h2 := rb.costCoeff
      omega

theorem rep_ne_coord {H : Finset ℤ} {L : ℕ} {a b : ℤ}
    (ra : Rep H L a) (rb : Rep H L b) (hab : a ≠ b) :
    ∃ z ∈ H, ra.coeff z ≠ rb.coeff z := by
  by_contra! h
  have hs : ∑ z ∈ H, ra.coeff z * z = ∑ z ∈ H, rb.coeff z * z :=
    Finset.sum_congr rfl (fun z hz => by rw [h z hz])
  rw [ra.evalCoeff, rb.evalCoeff] at hs
  have hd : (denom L : ℤ) ≠ 0 := by have := denom_pos L; omega
  exact hab ((mul_left_cancel₀ hd) hs)

/-- Use integer squares, so no finite probability measure is required. -/
def sqNorm (H : Finset ℤ) (v : ℤ → ℤ) : ℤ :=
  ∑ z ∈ H, (v z)^2

theorem sqNorm_nonneg (H : Finset ℤ) (v : ℤ → ℤ) : 0 ≤ sqNorm H v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem sqNorm_pos_of_ne {H : Finset ℤ} {v : ℤ → ℤ}
    (h : ∃ z ∈ H, v z ≠ 0) : 1 ≤ sqNorm H v := by
  obtain ⟨z,hz,hn⟩ := h
  have hp : 1 ≤ (v z)^2 := by
    have hh : 0 < (v z)^2 := sq_pos_of_ne_zero hn
    omega
  exact hp.trans (Finset.single_le_sum (f := fun z => (v z)^2)
    (fun z hz => sq_nonneg _) hz)

theorem sqNorm_parallelogram (H : Finset ℤ) (u v : ℤ → ℤ) :
    sqNorm H (fun z => u z + v z) + sqNorm H (fun z => u z - v z) =
      2 * (sqNorm H u + sqNorm H v) := by
  unfold sqNorm
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun z hz => by ring)

theorem sqNorm_le_cost (H : Finset ℤ) (v : ℤ → ℤ) :
    sqNorm H v ≤ ((∑ z ∈ H, (v z).natAbs : ℕ) : ℤ)^2 := by
  classical
  induction H using Finset.induction_on with
  | empty => simp [sqNorm]
  | @insert z H hz ih =>
    rw [sqNorm, Finset.sum_insert hz, Finset.sum_insert hz]
    change (v z)^2 + sqNorm H v ≤ _ 
    rw [Nat.cast_add]
    have hp : 0 ≤ ((v z).natAbs : ℤ) := by omega
    have hq : 0 ≤ ((∑ z ∈ H, (v z).natAbs : ℕ) : ℤ) := by omega
    have hs : ((v z).natAbs : ℤ)^2 = (v z)^2 := by
      by_cases hh : 0 ≤ v z
      · rw [Int.natAbs_of_nonneg hh]
      · have hh' : (v z).natAbs = (-v z).toNat := by omega
        rw [hh']
        have hcast : ((-v z).toNat : ℤ) = -v z := by omega
        rw [hcast]
        ring
    nlinarith only [ih, hs, mul_nonneg hp hq]

end Formalizations.MeetingMADArithmetic

