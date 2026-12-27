import Formalizations.MeetingMAD.Core
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Finite affine dissociation

The common denominator is a factorial. This deliberately uses larger, simpler
integer caps than a sharp rational bound. Only finiteness of the caps matters
for derivative survival.
-/

namespace Formalizations.MeetingMADArithmetic

open Set
open scoped BigOperators

def Independent (H : Finset ℤ) (M : ℕ) : Prop :=
  ∀ c : ℤ → ℤ, (∑ z ∈ H, c z) = 0 →
    (∑ z ∈ H, (c z).natAbs) ≤ M →
    (∑ z ∈ H, c z * z) = 0 →
    ∀ z ∈ H, c z = 0

theorem Independent.mono {H : Finset ℤ} {M K : ℕ}
    (h : Independent H M) (hk : K ≤ M) : Independent H K :=
  fun c hs hc he => h c hs (hc.trans hk) he

def denom (L : ℕ) : ℕ := L.factorial

def cost (L : ℕ) : ℕ := L * denom L

structure Rep (H : Finset ℤ) (L : ℕ) (x : ℤ) where
  coeff : ℤ → ℤ
  sumCoeff : (∑ z ∈ H, coeff z) = (denom L : ℤ)
  costCoeff : (∑ z ∈ H, (coeff z).natAbs) ≤ cost L
  evalCoeff : (∑ z ∈ H, coeff z * z) = (denom L : ℤ) * x

def Hull (H : Finset ℤ) (L : ℕ) : Set ℤ :=
  {x | Nonempty (Rep H L x)}

theorem denom_pos (L : ℕ) : 0 < denom L := Nat.factorial_pos _

theorem mem_hull_of_mem {H : Finset ℤ} {L : ℕ} (hL : 1 ≤ L)
    {x : ℤ} (hx : x ∈ H) : x ∈ Hull H L := by
  classical
  refine ⟨⟨fun z => if z = x then (denom L : ℤ) else 0, ?_, ?_, ?_⟩⟩
  · simp [hx]
  · rw [Finset.sum_eq_single x]
    · simpa [cost] using Nat.mul_le_mul_right (denom L) hL
    · intro z hz hne
      simp [hne]
    · intro hn
      contradiction
  · rw [Finset.sum_eq_single x]
    · simp
    · intro z hz hne
      simp [hne]
    · intro hn
      contradiction

theorem empty_hull (L : ℕ) : Hull ∅ L = ∅ := by
  ext x
  constructor
  · rintro ⟨r⟩
    have h := r.sumCoeff
    simp only [Finset.sum_empty] at h
    have hp := denom_pos L
    omega
  · simp

theorem empty_independent (M : ℕ) : Independent ∅ M := by
  intro c hs hc he z hz
  simp at hz

/-- The factorial denominator allows isolation of any nonzero coefficient in
a bounded relation, without a rational normalization choice. -/
theorem insert_independent {H : Finset ℤ} {M L : ℕ} (hH : Independent H M)
    (hML : M ≤ L) {x : ℤ} (hx : x ∉ Hull H L) (hL : 1 ≤ L) :
    Independent (insert x H) M := by
  classical
  have hxn : x ∉ H := fun hm => hx (mem_hull_of_mem hL hm)
  intro c hs hc he
  rw [Finset.sum_insert hxn] at hs hc he
  by_cases hcx : c x = 0
  · have hh := hH c (by simpa [hcx] using hs)
      (by simpa [hcx] using hc) (by simpa [hcx] using he)
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hm
    · exact hcx
    · exact hh z hm
  · exfalso
    let m := (c x).natAbs
    have hm : 0 < m := Int.natAbs_pos.mpr hcx
    have hmM : m ≤ M := by omega
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hm (hmM.trans hML)
    have hden : denom L = m * k := hk
    have hkpos : 0 < k := by
      have hh := denom_pos L
      rw [hden] at hh
      exact Nat.pos_of_ne_zero (by intro h; simp [h] at hh)
    have hkm : k ≤ denom L := by
      rw [hden]
      simpa using Nat.mul_le_mul_right k hm
    have hsign : ∃ s : ℤ, s.natAbs = 1 ∧ s * c x = -(m : ℤ) := by
      by_cases hpos : 0 < c x
      · refine ⟨-1, by decide, ?_⟩
        simp [m, Int.natAbs_of_nonneg (le_of_lt hpos)]
      · refine ⟨1, by decide, ?_⟩
        have hneg : c x < 0 := by omega
        omega
    obtain ⟨s, hsa, hsc⟩ := hsign
    let v : ℤ → ℤ := fun z => (k : ℤ) * s * c z
    have hvsum : (∑ z ∈ H, v z) = (denom L : ℤ) := by
      simp only [v, ← Finset.mul_sum]
      have hsz : (∑ z ∈ H, c z) = - c x := by omega
      rw [hsz]
      have hd : (denom L : ℤ) = (m : ℤ) * k := by exact_mod_cast hden
      nlinarith only [hsc, hd]
    have hveval : (∑ z ∈ H, v z * z) = (denom L : ℤ) * x := by
      have hv : ∀ z, v z * z = ((k : ℤ) * s) * (c z * z) := by intro z; simp [v]; ring
      simp_rw [hv, ← Finset.mul_sum]
      have hsz : (∑ z ∈ H, c z * z) = - (c x * x) := by omega
      rw [hsz]
      have hd : (denom L : ℤ) = (m : ℤ) * k := by exact_mod_cast hden
      calc
        _ = -(k : ℤ) * (s * c x) * x := by ring
        _ = _ := by rw [hsc, hd]; ring
    have hvcost : (∑ z ∈ H, (v z).natAbs) ≤ cost L := by
      simp only [v, Int.natAbs_mul, Int.natAbs_natCast, hsa, mul_one, ← Finset.mul_sum]
      unfold cost
      calc
        k * (∑ z ∈ H, (c z).natAbs) ≤ denom L * L :=
          Nat.mul_le_mul hkm (by omega)
        _ = L * denom L := Nat.mul_comm _ _
    exact hx ⟨⟨v,hvsum,hvcost,hveval⟩⟩

end Formalizations.MeetingMADArithmetic

