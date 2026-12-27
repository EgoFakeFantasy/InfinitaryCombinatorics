import Formalizations.MeetingMADArithmetic.Localization
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Log

namespace Formalizations.MeetingMADArithmetic

open Set

/-- Alternating dyadic intervals. Each of the two parities separately is
separated by a factor exceeding two, and together they cover the positive
natural integers. -/
def dyadic (e n : ℕ) : Finset ℤ :=
  (Finset.Ico (2^(2*n+e) : ℕ) (2^(2*n+e+1))).image (fun x : ℕ => (x : ℤ))

theorem mem_dyadic {e n : ℕ} {x : ℤ} :
    x ∈ dyadic e n ↔ ∃ t : ℕ, 2^(2*n+e) ≤ t ∧ t < 2^(2*n+e+1) ∧ (t : ℤ) = x := by
  constructor
  · intro hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨t,(Finset.mem_Ico.mp ht).1,(Finset.mem_Ico.mp ht).2,rfl⟩
  · rintro ⟨t,ht,ht',rfl⟩
    exact Finset.mem_image.mpr ⟨t,Finset.mem_Ico.mpr ⟨ht,ht'⟩,rfl⟩

theorem dyadic_separated (e : ℕ) : Separated (dyadic e) := by
  refine ⟨?_,?_⟩
  · intro n x hx
    obtain ⟨t,_,_,rfl⟩ := mem_dyadic.mp hx
    exact Int.natCast_nonneg _
  · intro i j x y hij hx hy
    obtain ⟨t,ht,ht',rfl⟩ := mem_dyadic.mp hx
    obtain ⟨s,hs,hs',rfl⟩ := mem_dyadic.mp hy
    have hpow : 2^(2*i+e+2) ≤ (2 : ℕ)^(2*j+e) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 2*i+e+2 = (2*i+e+1)+1 by omega, pow_succ] at hpow
    exact_mod_cast (show 2*t < s by omega)

theorem dyadic_cover {t : ℕ} (ht : 0 < t) :
    ∃ e : ℕ, e ≤ 1 ∧ ∃ n : ℕ, (t : ℤ) ∈ dyadic e n := by
  have hex : ∃ j : ℕ, t < 2^(j+1) := by
    refine ⟨t,?_⟩
    have hh : t < 2^t := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  let j := Nat.find hex
  have hj : t < 2^(j+1) := Nat.find_spec hex
  have hlow : 2^j ≤ t := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h,pow_zero]
      omega
    · by_contra! hlt
      have hlt' : t < 2^((j-1)+1) := by
        rw [show j-1+1=j by omega]
        exact hlt
      have hmin := Nat.find_min' hex hlt'
      change j ≤ j-1 at hmin
      omega
  refine ⟨j%2,by omega,j/2, mem_dyadic.mpr ⟨t,?_,?_,rfl⟩⟩
  · rw [show 2*(j/2)+j%2 = j by omega]
    exact hlow
  · rw [show 2*(j/2)+j%2 = j by omega]
    exact hj

end Formalizations.MeetingMADArithmetic

