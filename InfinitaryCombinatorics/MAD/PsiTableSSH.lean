import InfinitaryCombinatorics.MAD.PsiStarSSH
import InfinitaryCombinatorics.PCF.SubsetPowers

/-! # The Bonanzinga–Matveev problem under SSH

Tsaban, arXiv:1405.7208, Proposition 3.1 and Theorem 3.2.
The obstruction when the finite successors do not reach the continuum
uses only the ZFC jump in inclusion cofinality. The positive direction
uses the single-block covering theorem.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace.Stars

open Set Cardinal Invariants PCF
variable {A : Set (Set ℕ)} {X : Type} {d : Test}

private theorem d_uncountable : ℵ₀ < dominatingNumber :=
  aleph0_lt_boundingNumber.trans_le bounding_le_dominating

/-- In particular, the Hurewicz version counts families which catch
each table on infinitely many rows, with threshold 𝔟. -/
theorem table_below (ssh : ShelahStrong.{0}) [Infinite X] (h : #X ≤ threshold d) :
    minimumSize (TableFamily (X := X) d) = threshold d := by
  rw [table_number]
  refine max_eq_left ?_
  rcases (aleph0_le_mk X).eq_or_lt with e | lt
  · exact (finite_index_support 0 (by simpa only [Nat.cast_zero, aleph_zero] using e.symm)).trans h
  rw [support_formula ssh lt]
  split
  · next hc =>
    refine Order.succ_le_iff.mpr (h.lt_of_ne ?_)
    intro e
    rw [e] at hc
    exact (threshold_cofinality d).not_ge hc
  · exact h

theorem table_cof_below_d (ssh : ShelahStrong.{0}) [Infinite X] (h : #X ≤ dominatingNumber) :
    Order.cof (Table X) = dominatingNumber := by
  exact (table_cof X).trans ((table_number .menger X).symm.trans (table_below ssh (d := .menger) h))

/-- At and above 𝔡, countable cofinality gives strict inequality in ZFC. -/
theorem table_jump (h : dominatingNumber ≤ #X) (hc : (#X).ord.cof ≤ ℵ₀) :
    dominatingNumber * #X < Order.cof (Table X) := by
  have hx := d_uncountable.trans_le h
  let : Infinite X := aleph0_le_mk_iff.mp hx.le
  rw [table_cof, mul_eq_max d_uncountable.le hx.le, max_eq_right h]
  exact (fixedSets_cof_jump le_rfl hx hc).trans_le (le_max_right _ _)

/-- Every cardinal in a finite successor interval above 𝔡 has
uncountable cofinality, even if 𝔡 itself is singular. -/
theorem finite_gap_cofinality {κ : Cardinal} (lo : dominatingNumber ≤ κ)
    (n : ℕ) (hi : κ ≤ Order.succ^[n] dominatingNumber) : ℵ₀ < κ.ord.cof := by
  induction n with
  | zero =>
    have e := le_antisymm lo hi
    rw [← e]
    exact threshold_cofinality .menger
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hi
    rcases hi.eq_or_lt with e | l
    · have big := d_uncountable.trans_le lo
      have inf : ℵ₀ ≤ Order.succ^[n] dominatingNumber :=
        Order.lt_succ_iff.mp (big.trans_eq e)
      rw [e, (isRegular_succ inf).cof_ord]
      exact big.trans_eq e
    exact ih (Order.lt_succ_iff.mp l)

/-- If ℵ₀ successive steps fit below the continuum, their supremum
supplies the counterexample. -/
theorem exists_table_jump
    (gap : ¬ ∃ n : ℕ, 𝔠 = Order.succ^[n] dominatingNumber) :
    ∃ X : Type, dominatingNumber ≤ #X ∧ #X ≤ 𝔠 ∧
      dominatingNumber * #X < Order.cof (Table X) := by
  let f := fun n : ℕ => Order.succ^[n] dominatingNumber
  have step (n) : f n < f (n+1) := by
    simp only [f, Function.iterate_succ_apply', Order.lt_succ]
  have small (n) : f n < 𝔠 := by
    refine lt_of_le_of_ne ?_ (fun e => gap ⟨n, e.symm⟩)
    induction n with
    | zero => exact dominating_le_continuum
    | succ n ih =>
      change Order.succ^[n+1] dominatingNumber ≤ 𝔠
      rw [Function.iterate_succ_apply']
      exact Order.succ_le_iff.mpr (ih.lt_of_ne (fun e => gap ⟨n, e.symm⟩))
  let κ := ⨆ n, f n
  have le (n) : f n ≤ κ := le_ciSup (f := f) Cardinal.bddAbove_of_small n
  have cf : κ.ord.cof ≤ ℵ₀ := by
    by_contra! lt
    have bad : κ < κ := iSup_lt_of_lt_cof_ord (f := f) (by rwa [mk_nat])
      (fun n => (step n).trans_le (le _))
    exact lt_irrefl _ bad
  have lo : dominatingNumber ≤ #κ.ord.ToType := (le 0).trans_eq (mk_ord_toType _).symm
  exact ⟨κ.ord.ToType, lo, (mk_ord_toType _).trans_le (ciSup_le' (fun n => (small n).le)),
    table_jump lo (by rwa [mk_ord_toType])⟩

/-- Tsaban 3.2(2). Quantification includes the countably infinite case. -/
theorem table_product_iff (ssh : ShelahStrong.{0}) :
    (∀ X : Type, Infinite X → #X ≤ 𝔠 → Order.cof (Table X) = dominatingNumber * #X) ↔
      ∃ n : ℕ, 𝔠 = Order.succ^[n] dominatingNumber := by
  constructor
  · intro all
    by_contra gap
    obtain ⟨X, lo, hi, jump⟩ := exists_table_jump gap
    exact jump.ne (all X (aleph0_le_mk_iff.mp (d_uncountable.le.trans lo)) hi).symm
  rintro ⟨n, e⟩ X inf hi
  rw [mul_eq_max d_uncountable.le (aleph0_le_mk X)]
  rcases le_total #X dominatingNumber with l | l
  · rw [table_cof_below_d ssh l, max_eq_left l]
  rw [table_cof, support_of_cof ssh (finite_gap_cofinality l n (hi.trans_eq e))]

end InfinitaryCombinatorics.TBE.PsiSpace.Stars
