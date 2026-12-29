import InfinitaryCombinatorics.MAD.WeightTest

/-!
# Mapping one block into a weighted row

The numerical test on a single finite block gives a map with a
uniform loss independent of the block. Use the largest strict integral
ratio and distribute copies of each target point in a rectangle.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth
open Set

variable {C D : ℕ → Set ℕ} {h g : ℕ → ℕ} {t m N : ℕ}

/-- A block of size m and allowance t can request all ratios r it
strictly exceeds. Each requested ratio has to occur on a block of C
of index at least N with at most the given allowance. -/
def Fits (C : ℕ → Set ℕ) (h : ℕ → ℕ) (N t m : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → r * t < m → ∃ n ≥ N, h n ≤ t ∧ r * h n < (C n).ncard

theorem fits_of_test (hc : ∀ n, (C n).Finite)
    (disj : Pairwise (fun i j => Disjoint (C i) (C j)))
    {A : Set ℕ} (fin : A.Finite) {f : ℕ → ℕ}
    (test : ∀ s : Set ℕ, (∀ n, (s ∩ C n).ncard ≤ h n) → (f ⁻¹' s ∩ A).ncard ≤ t)
    (late : ∀ x ∈ A, ∀ n, f x ∈ C n → N ≤ n) :
    Fits C h N (2*t) A.ncard := by
  intro r hr big
  have high : (r+1) * t < A.ncard := by
    rw [← mul_assoc] at big
    exact (Nat.mul_le_mul_right _ (by omega : r+1 ≤ r*2)).trans_lt big
  obtain ⟨n,hn,low,hit⟩ := size_test hc disj fin test late high
  exact ⟨n,hn,low.trans (by omega),hit⟩

private theorem room (pos : ∀ n, 0 < h n) (ht : 0 < t)
    (ok : Fits C h N t m) (big : t < m) :
    ∃ n ≥ N, ∃ p : ℕ, m ≤ (C n).ncard * p ∧ h n * p ≤ 3*t := by
  let r := (m-1) / t
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le ht).mpr (by omega)
  have lt : r * t < m := (Nat.div_mul_le_self _ _).trans_lt (by omega)
  have le : m ≤ (r+1) * t := by
    have step : m-1 < (r+1) * t := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self r)
    omega
  obtain ⟨n,hn,low,cap⟩ := ok r hr lt
  let p := (2*t) / h n + 1
  have enough : 2*t ≤ h n * p := by
    rw [mul_comm (h n)]
    exact le_of_lt ((Nat.div_lt_iff_lt_mul (pos n)).mp (Nat.lt_succ_self _))
  refine ⟨n,hn,p,le.trans ?_,?_⟩
  · calc
      (r+1) * t ≤ (r*2) * t := Nat.mul_le_mul_right _ (by omega)
      _ = r * (2*t) := mul_assoc _ _ _
      _ ≤ r * (h n * p) := Nat.mul_le_mul_left _ enough
      _ ≤ (C n).ncard * p := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ cap.le
  rw [mul_comm]
  change ((2*t) / h n + 1) * h n ≤ _
  rw [add_mul,one_mul]
  have := Nat.div_mul_le_self (2*t) (h n)
  omega

/-- Either use the identity on a short block or land entirely on a
block of index at least N. The latter clause controls finite fibres. -/
theorem Fits.map (ok : Fits C h N t m) (hc : ∀ n, (C n).Finite)
    (pos : ∀ n, 0 < h n) (ht : 0 < t) {A : Set ℕ} (fin : A.Finite) (len : A.ncard = m) :
    ∃ f : ℕ → ℕ, (∀ x ∈ A, f x = x ∨ ∃ n ≥ N, f x ∈ C n) ∧
      ∀ (s : Set ℕ) (r : ℕ), (∀ n, (s ∩ C n).ncard ≤ r * h n) →
        (f ⁻¹' s ∩ A).ncard ≤ (r+1) * (3*t) := by
  rcases le_or_gt m t with small|big
  · refine ⟨id,fun _ _ => Or.inl rfl,fun s r _ => ?_⟩
    exact (ncard_le_ncard inter_subset_right fin).trans
      ((len.trans_le small).trans ((show t ≤ 3*t by omega).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))))
  obtain ⟨n,late,p,wide,loss⟩ := room pos ht ok big
  obtain ⟨e,into,inj⟩ := inject_rectangle fin (hc n) (len.trans_le wide)
  let f (x) := (e x).1
  refine ⟨f,fun x hx => Or.inr ⟨n,late,(into hx).1⟩,fun s r bound => ?_⟩
  have maps : MapsTo e (f ⁻¹' s ∩ A) ((s ∩ C n) ×ˢ Iio p) :=
    fun x hx => ⟨⟨hx.1,(into hx.2).1⟩,(into hx.2).2⟩
  have le := ncard_le_ncard_of_injOn e maps (inj.mono inter_subset_right)
    (((hc n).subset inter_subset_right).prod (finite_Iio p))
  rw [ncard_prod,ncard_Iio_nat] at le
  apply le.trans
  apply (Nat.mul_le_mul_right p (bound n)).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul (Nat.le_succ _) loss

end InfinitaryCombinatorics.SetIdeal.weightedWidth
