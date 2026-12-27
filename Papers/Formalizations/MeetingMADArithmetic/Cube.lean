import Formalizations.MeetingMADArithmetic.Vector

namespace Formalizations.MeetingMADArithmetic

open Set
open scoped BigOperators

def signedSum {ι : Type*} (s : Finset ι) (v : ι → ℤ → ℤ) (σ : ι → Bool) (z : ℤ) : ℤ :=
  ∑ i ∈ s, if σ i then v i z else -v i z

/-- Deterministic sign selection is the elementary parallelogram version of
the Rademacher second moment argument. -/
theorem exists_big_sign {ι : Type*} (H : Finset ℤ) (s : Finset ι)
    (v : ι → ℤ → ℤ) :
    ∃ σ : ι → Bool, (∑ i ∈ s, sqNorm H (v i)) ≤ sqNorm H (signedSum s v σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => true, by simp [signedSum, sqNorm]⟩
  | @insert i s hi ih =>
    obtain ⟨σ, hs⟩ := ih
    let σp := Function.update σ i true
    let σm := Function.update σ i false
    let w := signedSum s v σ
    have hsame (b : Bool) (z : ℤ) :
        signedSum s v (Function.update σ i b) z = w z := by
      unfold signedSum w
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (by intro h; subst j; exact hi hj)]
    have hp : signedSum (insert i s) v σp = fun z => w z + v i z := by
      funext z
      simp only [signedSum, Finset.sum_insert hi, σp, Function.update_self, ite_true]
      rw [show (∑ j ∈ s, if Function.update σ i true j then v j z else -v j z) = w z
        from hsame true z]
      ring
    have hm : signedSum (insert i s) v σm = fun z => w z - v i z := by
      funext z
      simp only [signedSum, Finset.sum_insert hi, σm, Function.update_self, Bool.false_eq_true, ite_false]
      rw [show (∑ j ∈ s, if Function.update σ i false j then v j z else -v j z) = w z
        from hsame false z]
      ring
    have hs' : (∑ i ∈ s, sqNorm H (v i)) ≤ sqNorm H w := hs
    have hpar := sqNorm_parallelogram H w (v i)
    by_cases h : sqNorm H w + sqNorm H (v i) ≤ sqNorm H (fun z => w z + v i z)
    · refine ⟨σp,?_⟩
      rw [hp,Finset.sum_insert hi]
      omega
    · refine ⟨σm,?_⟩
      rw [hm,Finset.sum_insert hi]
      omega

/-- Affine cube, with positive steps (repetitions are allowed). -/
def Cube (d : ℕ) (A : Set ℤ) : Prop :=
  ∃ b : ℤ, ∃ u : Fin d → ℤ, (∀ i, 0 < u i) ∧
    ∀ S : Finset (Fin d), b + ∑ i ∈ S, u i ∈ A

def cubeCap (L : ℕ) : ℕ := (2 * cost L)^2

theorem cube_hull_bound {H : Finset ℤ} {L d : ℕ}
    (hH : Independent H (4 * cost L)) (hc : Cube d (Hull H L)) :
    d ≤ cubeCap L := by
  classical
  obtain ⟨b,u,hu,hc⟩ := hc
  let x (S : Finset (Fin d)) : ℤ := b + ∑ i ∈ S, u i
  have hr (S : Finset (Fin d)) : Nonempty (Rep H L (x S)) := hc S
  let a (S : Finset (Fin d)) : Rep H L (x S) := Classical.choice (hr S)
  let v (i : Fin d) (z : ℤ) : ℤ := (a {i}).coeff z - (a ∅).coeff z
  have hvec (S : Finset (Fin d)) (z : ℤ) (hz : z ∈ H) :
      (a S).coeff z = (a ∅).coeff z + ∑ i ∈ S, v i z := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have hpar : x (insert i S) + x ∅ = x S + x {i} := by
        simp [x, Finset.sum_insert hi]
        ring
      have hh := rep_parallelogram hH (a (insert i S)) (a ∅) (a S) (a {i}) hpar z hz
      rw [ih] at hh
      rw [Finset.sum_insert hi]
      dsimp [v] at hh ⊢
      omega
  have hvpos (i : Fin d) : (1 : ℤ) ≤ sqNorm H (v i) := by
    have hne : x {i} ≠ x ∅ := by
      simp [x]
      have := hu i
      omega
    obtain ⟨z,hz,hzn⟩ := rep_ne_coord (a {i}) (a ∅) hne
    apply sqNorm_pos_of_ne
    exact ⟨z,hz,by dsimp [v]; omega⟩
  obtain ⟨σ,hσ⟩ := exists_big_sign H (Finset.univ : Finset (Fin d)) v
  let P : Finset (Fin d) := Finset.univ.filter (fun i => σ i = true)
  let Q : Finset (Fin d) := Finset.univ.filter (fun i => σ i = false)
  have hPQ (z : ℤ) : signedSum Finset.univ v σ z =
      (∑ i ∈ P, v i z) - (∑ i ∈ Q, v i z) := by
    unfold signedSum P Q
    simp only [Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    cases σ i <;> simp
  have hdiff (z : ℤ) (hz : z ∈ H) : signedSum Finset.univ v σ z =
      (a P).coeff z - (a Q).coeff z := by
    rw [hPQ, hvec P z hz, hvec Q z hz]
    ring
  have hnorm : sqNorm H (signedSum Finset.univ v σ) =
      sqNorm H (fun z => (a P).coeff z - (a Q).coeff z) := by
    unfold sqNorm
    exact Finset.sum_congr rfl (fun z hz => by rw [hdiff z hz])
  have hupper : sqNorm H (signedSum Finset.univ v σ) ≤ (cubeCap L : ℤ) := by
    rw [hnorm]
    apply le_trans (sqNorm_le_cost H _)
    have hcost := rep_difference_cost (a P) (a Q)
    have hi := Nat.pow_le_pow_left hcost 2
    unfold cubeCap
    exact_mod_cast hi
  have hlower : (d : ℤ) ≤ ∑ i ∈ (Finset.univ : Finset (Fin d)), sqNorm H (v i) := by
    have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d)))
      (fun i hi => hvpos i)
    simpa using ht
  exact_mod_cast hlower.trans (hσ.trans hupper)

end Formalizations.MeetingMADArithmetic

