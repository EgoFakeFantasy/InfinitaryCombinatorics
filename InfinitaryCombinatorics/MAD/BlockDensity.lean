import InfinitaryCombinatorics.MAD.BlockSSWidth
import InfinitaryCombinatorics.Filters.Density

/-!
# Block-density ideals

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Definition 68.
All rows of a block sequence are nonempty. We use finite level sets
at every integer cutoff and prove the exact equivalence with the
limit of the ratios, including for ordinary initial segments.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockDensity

open Set SetIdeal Filter Topology
open scoped ENNReal

noncomputable section

open Classical in
def keep (s : Finset ℕ) (a : Set ℕ) := s.filter (· ∈ a)

@[simp] theorem mem_keep {x : ℕ} {s : Finset ℕ} {a : Set ℕ} :
    x ∈ keep s a ↔ x ∈ s ∧ x ∈ a := by
  classical
  exact Finset.mem_filter

def Grid (b : ℕ → Finset ℕ) := BlockSeq fun i => (b i : Set ℕ)

variable {b : ℕ → Finset ℕ}

theorem Grid.pos (h : Grid b) (i : ℕ) : 0 < (b i).card :=
  Finset.card_pos.mpr (show (b i).Nonempty from BlockSeq.live h i)

def heavy (b : ℕ → Finset ℕ) (d : ℕ) (a : Set ℕ) :=
  {i | (b i).card ≤ d * (keep (b i) a).card}

/-- Integer cutoffs work equally for rows and initial segments. -/
theorem ratios_iff (u v : ℕ → ℕ) (hv : ∀ᶠ n in atTop, 0 < v n) :
    Tendsto (fun n => (u n : ℝ≥0∞) * (v n : ℝ≥0∞)⁻¹) atTop (𝓝 0) ↔
      ∀ d : ℕ, {n | v n ≤ d * u n}.Finite := by
  have cancel (d n : ℕ) (hd : 0 < d) :
      (d : ℝ≥0∞)⁻¹ * ((d : ℝ≥0∞) * n) = n := by
    rw [← mul_assoc,ENNReal.inv_mul_cancel (by positivity) (by simp),one_mul]
  constructor
  · intro l d
    let D := d+1
    have p : 0 < (D : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by simp)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (((tendsto_order.mp l).2 _ p).and hv)
    apply (finite_lt_nat N).subset
    intro i m
    exact lt_of_not_ge fun le => by
      obtain ⟨lt,pos⟩ := hN i le
      apply lt.not_ge
      have t : (v i : ℝ≥0∞) ≤ D * (u i : ℝ≥0∞) := by
        exact_mod_cast (show v i ≤ d * u i from m).trans
          (Nat.mul_le_mul_right _ (Nat.le_succ d))
      calc
        _ = (D : ℝ≥0∞)⁻¹ * ((v i : ℝ≥0∞) * (v i : ℝ≥0∞)⁻¹) := by
          rw [ENNReal.mul_inv_cancel (by positivity) (by simp),mul_one]
        _ ≤ (D : ℝ≥0∞)⁻¹ * ((D * (u i : ℝ≥0∞)) * (v i : ℝ≥0∞)⁻¹) :=
          mul_le_mul' le_rfl (mul_le_mul' t le_rfl)
        _ = _ := by rw [← mul_assoc,cancel _ _ (Nat.succ_pos d)]
  intro h
  refine tendsto_order.mpr ⟨fun _ m => (not_lt_of_ge zero_le m).elim,fun ε p => ?_⟩
  obtain ⟨d,lt,hd⟩ := (((tendsto_order.mp ENNReal.tendsto_inv_nat_nhds_zero).2 ε p).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨N,t⟩ := (h d).bddAbove
  filter_upwards [eventually_gt_atTop N] with n m
  have s : d * u n < v n := lt_of_not_ge fun e => m.not_ge (t e)
  have e : (d : ℝ≥0∞) * (u n : ℝ≥0∞) ≤ v n := by exact_mod_cast s.le
  refine lt_of_le_of_lt ?_ lt
  calc
    _ = ((d : ℝ≥0∞)⁻¹ * ((d : ℝ≥0∞) * u n)) * (v n : ℝ≥0∞)⁻¹ := by rw [cancel _ _ hd]
    _ ≤ ((d : ℝ≥0∞)⁻¹ * v n) * (v n : ℝ≥0∞)⁻¹ :=
      mul_le_mul' (mul_le_mul' le_rfl e) le_rfl
    _ ≤ _ := by
      rw [mul_assoc]
      exact (mul_le_mul' le_rfl (ENNReal.mul_inv_le_one _)).trans_eq (mul_one _)

theorem density_cutoff (a : Set ℕ) :
    densityZero.Small (· ∈ a) ↔ ∀ d : ℕ, {i | i ≤ d * prefixCount a i}.Finite :=
  (densityZero_iff a).trans (ratios_iff (prefixCount a) id (eventually_gt_atTop 0))

theorem keep_union (s : Finset ℕ) (a c : Set ℕ) :
    (keep s (a ∪ c)).card ≤ (keep s a).card + (keep s c).card := by
  have e : keep s (a ∪ c) = keep s a ∪ keep s c := by ext; simp [and_or_left]
  rw [e]
  exact Finset.card_union_le _ _

def ideal (b : ℕ → Finset ℕ) (h : Grid b) : SetIdeal ℕ where
  Small a := ∀ d : ℕ, (heavy b d {x | a x}).Finite
  empty_small := by
    intro d
    apply finite_empty.subset
    intro i e
    have l : (b i).card ≤ d * (keep (b i) ∅).card := e
    have z : keep (b i) ∅ = ∅ := by ext; simp
    rw [z,Finset.card_empty,mul_zero] at l
    exact ((h.pos i).not_ge l).elim
  subset_small := by
    intro a c sm sub d
    refine (sm d).subset fun i m => le_trans (show
      (b i).card ≤ d * (keep (b i) {x | c x}).card from m) (Nat.mul_le_mul_left _ ?_)
    exact Finset.card_le_card fun x hx =>
      mem_keep.mpr ⟨(mem_keep.mp hx).1,sub x (mem_keep.mp hx).2⟩
  union_small := by
    intro a c p q d
    apply ((p (2*d)).union (q (2*d))).subset
    intro i m
    have l := (show (b i).card ≤ d * (keep (b i) ({x | a x} ∪ {x | c x})).card from m).trans
      (Nat.mul_le_mul_left _ (keep_union _ _ _))
    by_contra bad
    have k := not_or.mp (show ¬ (i ∈ heavy b (2*d) {x | a x} ∨
      i ∈ heavy b (2*d) {x | c x}) from bad)
    have x : 2*d * (keep (b i) {x | a x}).card < (b i).card := lt_of_not_ge k.1
    have y : 2*d * (keep (b i) {x | c x}).card < (b i).card := lt_of_not_ge k.2
    rw [Nat.mul_add] at l
    rw [Nat.mul_assoc] at x y
    omega

theorem ideal_iff (h : Grid b) (a : Set ℕ) :
    (ideal b h).Small (· ∈ a) ↔ Tendsto (fun i =>
      ((keep (b i) a).card : ℝ≥0∞) * ((b i).card : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
  (ratios_iff _ _ (Eventually.of_forall h.pos)).symm

theorem finite_small (h : Grid b) {c : Set ℕ} (e : c.Finite) :
    (ideal b h).Small (· ∈ c) := by
  intro d
  apply (BlockSeq.touch h e).subset
  intro i m
  have l := (h.pos i).trans_le (show (b i).card ≤ d * (keep (b i) c).card from m)
  have p : 0 < (keep (b i) c).card := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,mul_zero] at l
    exact lt_irrefl _ l
  obtain ⟨x,hx⟩ := Finset.card_pos.mp p
  exact ⟨x,mem_keep.mp hx⟩

end
end InfinitaryCombinatorics.MADTheory.BlockDensity
