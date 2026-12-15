import InfinitaryCombinatorics.Invariants.Prediction

/-! The repository law has a fair row at index zero. Encode increasingly
long prefixes of that row. At step n, the preceding answers reveal at
most n² bits, whereas a correct answer determines (n+1)² bits. -/
namespace InfinitaryCombinatorics.Invariants.Prediction
open Set Cardinal Relational SetIdeal Cichon MeasureTheory Filter
open scoped NNReal ENNReal

private def readBits (m : ℕ) (x : Real₂) (i : Fin m) := x (Nat.pair 0 i)

private theorem prefix_mass (m : ℕ) (s : Set Real₂)
    (same : ∀ x ∈ s, ∀ y ∈ s, readBits m x = readBits m y) :
    law s ≤ (2⁻¹ : ℝ≥0∞)^m := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  let e : ℕ ↪ ℕ := ⟨Nat.pair 0,fun _ _ h => (Nat.pair_eq_pair.mp h).2⟩
  refine (measure_mono (μ := law)
    (t := Set.pi (↑((Finset.range m).map e)) (fun i => {x i})) ?_).trans ?_
  · intro y hy i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hi
    exact congrFun (same y hy x hx) ⟨k,Finset.mem_range.mp hk⟩
  have fair (k : ℕ) : coin (e k) {x (e k)} = (2⁻¹ : ℝ≥0∞) := by
    rw [show e k = Nat.pair 0 k from rfl,row_probability]
    cases x (Nat.pair 0 k) <;> norm_num [chance]
  unfold law
  rw [Measure.infinitePi_pi coin (fun _ _ => measurableSet_singleton _),Finset.prod_map]
  simp only [fair,Finset.prod_const,Finset.card_range,le_refl]

private theorem step_bound (n : ℕ) (s : Set Real₂)
    (same : ∀ x ∈ s, ∀ y ∈ s, readBits (n*n) x = readBits (n*n) y →
      readBits ((n+1)*(n+1)) x = readBits ((n+1)*(n+1)) y) :
    law s ≤ (2⁻¹ : ℝ≥0∞)^n := by
  let T (a : Fin (n*n) → Bool) := {x ∈ s | readBits (n*n) x = a}
  have bound (a) : law (T a) ≤ (2⁻¹ : ℝ≥0∞)^((n+1)*(n+1)) :=
    prefix_mass _ _ fun x hx y hy => same x hx.1 y hy.1 (hx.2.trans hy.2.symm)
  have sub : s ⊆ ⋃ a, T a := fun x hx => mem_iUnion.mpr ⟨_,hx,rfl⟩
  refine (measure_mono sub).trans ((measure_iUnion_le T).trans
    ((ENNReal.tsum_le_tsum bound).trans ?_))
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
    show (n+1)*(n+1) = n*n + (2*n+1) by ring,pow_add,← ENNReal.inv_pow (a := 2) (n := n*n),
    ENNReal.mul_inv_cancel_left (by positivity) (by finiteness)]
  exact pow_le_pow_of_le_one bot_le (by norm_num) (by omega)

theorem measurable_code :
    ∃ code : Real₂ → ℕ → ℕ, Measurable code ∧
      ∀ p : Predictor, nullIdeal.Small (· ∈ {x | Predicts (code x) p}) := by
  choose e inj using fun m => Countable.exists_injective_nat (Fin m → Bool)
  let code (x : Real₂) (n : ℕ) := e _ (readBits ((n+1)*(n+1)) x)
  have small (p : Predictor) : nullIdeal.Small (· ∈ {x | Predicts (code x) p}) := by
    let A (k : ℕ) := {x : Real₂ | ∀ n ≥ k, n ∈ p.1.val →
      p.2 n (fun i => code x i) = code x n}
    have fixed (k : ℕ) : law (A k) = 0 := by
      apply nonpos_iff_eq_zero.mp
      refine ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (2⁻¹ : ℝ≥0∞) < 1 by norm_num)) fun m => ?_
      obtain ⟨n,hn,l⟩ := infinite_exists_gt p.1.property (max m k)
      refine (step_bound n (A k) ?_).trans
        (pow_le_pow_of_le_one bot_le (by norm_num) ((le_max_left _ _).trans l.le))
      intro x hx y hy eq
      have prev : (fun i : Fin n => code x i) = fun i : Fin n => code y i := by
        funext i
        apply congrArg (e _)
        funext j
        exact congrFun eq ⟨j.val,j.isLt.trans_le (Nat.mul_le_mul i.isLt i.isLt)⟩
      have kn := (le_max_right _ _).trans l.le
      exact inj _ ((hx n kn hn).symm.trans ((congrArg (p.2 n) prev).trans (hy n kn hn)))
    exact measure_mono_null (fun x hx => mem_iUnion.mpr (show ∃ k, x ∈ A k from hx)) (measure_iUnion_null fixed)
  refine ⟨code,Measurable.of_eval (fun n => ?_),small⟩
  exact (measurable_of_countable (e ((n+1)*(n+1)))).comp
    (Measurable.of_eval fun i => measurable_pi_apply _)

theorem null_le : GT (membership nullIdeal) Predicts := by
  obtain ⟨code,_,small⟩ := measurable_code
  exact ⟨code,fun p => ⟨_,small p⟩,fun _ _ => id⟩

end InfinitaryCombinatorics.Invariants.Prediction
