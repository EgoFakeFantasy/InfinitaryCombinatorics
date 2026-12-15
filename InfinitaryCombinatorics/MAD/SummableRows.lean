import InfinitaryCombinatorics.Filters.Summable
import InfinitaryCombinatorics.Filters.Blass

/-!
# Successive Rudin–Blass witnesses for summable ideals

Chodounský–Guzmán–Hrušák, arXiv:1501.02400, Lemma 7 (after Farah).
Retain finite, nonempty, successive fibres. Between fibres reserve
enough mass to make the unused set positive. Zero target weights
are harmless because the error budget is strictly positive.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set
open scoped ENNReal NNReal

structure SuccessiveRB (I J : SetIdeal ℕ) where
  row : ℕ → Set ℕ
  fin : ∀ i, (row i).Finite
  live : ∀ i, (row i).Nonempty
  sep : ∀ ⦃i j⦄, i < j → ∀ a ∈ row i, ∀ b ∈ row j, a < b
  test : ∀ X : Set ℕ, I.Small (· ∈ X) ↔ J.Small (· ∈ (⋃ i ∈ X, row i : Set ℕ))

namespace SuccessiveRB
variable {I J : SetIdeal ℕ} (d : SuccessiveRB I J)

theorem unique {k i j} (a : k ∈ d.row i) (b : k ∈ d.row j) : i = j := by
  rcases lt_trichotomy i j with l | e | l
  · exact (lt_irrefl _ (d.sep l _ a _ b)).elim
  · exact e
  exact (lt_irrefl _ (d.sep l _ b _ a)).elim

theorem rb : RudinBlass I (J.localize (⋃ i, d.row i : Set ℕ)) := by
  classical
  let f (k : ℕ) := if h : k ∈ ⋃ i, d.row i then (mem_iUnion.mp h).choose else k
  have label (k i) (m : k ∈ d.row i) : f k = i := by
    have e : k ∈ ⋃ i, d.row i := mem_iUnion.mpr ⟨i,m⟩
    rw [show f k = (mem_iUnion.mp e).choose from dif_pos e]
    exact d.unique (mem_iUnion.mp e).choose_spec m
  refine ⟨f,(finiteToOne_iff f).mpr fun i => ((d.fin i).insert i).subset ?_,?_⟩
  · intro k m
    have e : f k = i := m
    by_cases h : k ∈ ⋃ i, d.row i
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact mem_insert_of_mem _ ((label k j hj).symm.trans e ▸ hj)
    exact mem_insert_iff.mpr (Or.inl ((show f k = k from dif_neg h).symm.trans e))
  apply PcfProject.Ideal.ext
  intro X
  have eq : {k | X (f k) ∧ k ∈ ⋃ i, d.row i} = ⋃ i ∈ {i | X i}, d.row i := by
    ext k
    constructor
    · rintro ⟨h,m⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp m
      exact mem_iUnion₂.mpr ⟨i,label k i hi ▸ h,hi⟩
    intro h
    obtain ⟨i,a,b⟩ := mem_iUnion₂.mp h
    exact ⟨(label k i b).symm ▸ (show X i from a),mem_iUnion.mpr ⟨i,b⟩⟩
  change J.Small (· ∈ {k | X (f k) ∧ k ∈ ⋃ i, d.row i}) ↔ I.Small X
  rw [eq]
  exact (d.test _).symm

theorem positive (h : I.IsProper) : J.Positive (⋃ i, d.row i) := by
  intro m
  exact h ((d.test univ).mpr (by simpa using m))

end SuccessiveRB

variable {v : ℕ → ℝ≥0}

private theorem block_gt (pv : (summableIdeal v).IsProper) (n : ℕ) (b : ℝ≥0) :
    ∃ r, (b : ℝ≥0∞) < weight v (Ici n ∩ Iio r) := by
  by_contra! h
  have k : (summableIdeal v).Small (· ∈ Ici n) := by
    change weight v (Ici n) ≠ ∞
    rw [(weight_submeasure v).lsc_iff.mp (weight_lsc v)]
    exact ne_of_lt ((iSup_le h).trans_lt ENNReal.coe_lt_top)
  have z : (summableIdeal v).Small (· ∈ Iio n) :=
    (weight_submeasure v).exh_fin ((weight_submeasure v).finite_exh (finite_lt_nat n))
  exact pv ((summableIdeal v).subset_small ((summableIdeal v).union_small k z)
    fun i _ => le_or_gt n i)

/-- Stop at the first strict overshoot. -/
theorem block_near (pv : (summableIdeal v).IsProper) (tv : Tall (summableIdeal v))
    (b ε : ℝ≥0) (e : 0 < ε) (k : ℕ) :
    ∃ r : ℕ, ∃ a : Set ℕ, a.Finite ∧ a.Nonempty ∧
      (∀ i ∈ a, k ≤ i ∧ i < r) ∧ (b : ℝ≥0∞) < weight v a ∧
      weight v a ≤ (b : ℝ≥0∞) + ε := by
  classical
  obtain ⟨n,t⟩ := (summable_tall_iff v).mp tv _ (ENNReal.coe_pos.mpr e)
  let m := max n k
  have ex := block_gt pv m b
  have lt := Nat.find_spec ex
  have pos : (Ici m ∩ Iio (Nat.find ex)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,(weight_submeasure v).empty] at lt
    exact lt.not_ge bot_le
  refine ⟨_,_,(finite_lt_nat _).subset inter_subset_right,pos,
    fun i hi => ⟨(le_max_right _ _).trans hi.1,hi.2⟩,lt,?_⟩
  obtain ⟨i,hi,hi'⟩ := pos
  let j := Nat.find ex - 1
  have mj : m ≤ j := (show m ≤ i from hi).trans (Nat.le_sub_one_of_lt hi')
  have jlt : j < Nat.find ex := Nat.sub_lt (Nat.zero_le i |>.trans_lt hi') (by decide)
  have prev : weight v (Ici m ∩ Iio j) ≤ b := le_of_not_gt (Nat.find_min ex jlt)
  have sub : Ici m ∩ Iio (Nat.find ex) ⊆ (Ici m ∩ Iio j) ∪ {j} := by
    rintro a ⟨lo,up⟩
    exact (Nat.le_sub_one_of_lt up).lt_or_eq.imp (fun h => ⟨lo,h⟩) (fun h => h)
  refine ((weight_submeasure v).mono sub).trans (((weight_submeasure v).union _ _).trans
    (add_le_add prev ?_))
  rw [weight_singleton]
  exact t _ ((le_max_left _ _).trans mj)

private theorem weight_rows (v : ℕ → ℝ≥0) {a : ℕ → Set ℕ}
    (sep : ∀ ⦃i j k⦄, k ∈ a i → k ∈ a j → i = j) (X : Set ℕ) :
    weight v (⋃ i ∈ X, a i) = ∑' i, X.indicator (fun n => weight v (a n)) i := by
  classical
  let z := fun n => (v n : ℝ≥0∞)
  let t (i k : ℕ) := (a i).indicator z k
  have eq (i : ℕ) : X.indicator (fun n => weight v (a n)) i =
      ∑' k, X.indicator (fun n => t n k) i := by
    by_cases h : i ∈ X
    · simp [h,weight,t,z]
    simp [h]
  simp_rw [eq]
  rw [ENNReal.tsum_comm]
  unfold weight
  apply tsum_congr
  intro k
  by_cases h : k ∈ ⋃ i ∈ X, a i
  · rw [indicator_of_mem h]
    obtain ⟨i,m,n⟩ := mem_iUnion₂.mp h
    rw [tsum_eq_single i]
    · simp [t,n,m,z]
    intro j ne
    have e : k ∉ a j := fun l => ne (sep l n)
    by_cases u : j ∈ X <;> simp [u,e,t]
  rw [indicator_of_notMem h]
  symm
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  by_cases u : i ∈ X
  · have e : k ∉ a i := fun l => h (mem_iUnion₂.mpr ⟨i,u,l⟩)
    simp [u,e,t]
  simp [u]

/-- The unused coordinates are positive even when every second row
has weight zero on the target side. -/
theorem summable_rows (u : ℕ → ℝ≥0) (pv : (summableIdeal v).IsProper)
    (tv : Tall (summableIdeal v)) :
    ∃ d : SuccessiveRB (summableIdeal u) (summableIdeal v),
      (summableIdeal v).Positive (⋃ i, d.row i)ᶜ := by
  obtain ⟨ε,pe,fe⟩ := ENNReal.exists_pos_sum_of_countable (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  choose r gap fg ng lg wg hg using fun i k => block_near pv tv (v i) (ε i) (pe i) k
  choose t sel fs ns ls ws hi using fun i k => block_near pv tv (u i) (ε i) (pe i) (r i k)
  let f (n : ℕ) : ℕ := Nat.rec 0 t n
  let A (i) := sel i (f i)
  let B (i) := gap i (f i)
  have lr (i : ℕ) : f i < r i (f i) := by
    obtain ⟨x,hx⟩ := ng i (f i)
    exact lt_of_le_of_lt (lg _ _ _ hx).1 (lg _ _ _ hx).2
  have rf (i : ℕ) : r i (f i) < f (i+1) := by
    obtain ⟨x,hx⟩ := ns i (f i)
    exact lt_of_le_of_lt (ls _ _ _ hx).1 (ls _ _ _ hx).2
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun i => (lr i).trans (rf i)
  have sep {i j : ℕ} (ij : i < j) (a) (x : a ∈ A i) (b) (y : b ∈ A j) : a < b :=
    lt_of_lt_of_le (ls i _ _ x).2 ((mono.monotone ij).trans ((lr j).le.trans (ls j _ _ y).1))
  have gb {i j : ℕ} (ij : i < j) (a) (x : a ∈ B i) (b) (y : b ∈ B j) : a < b :=
    lt_of_lt_of_le ((lg i _ _ x).2.trans (rf i)) ((mono.monotone ij).trans (lg j _ _ y).1)
  have unique {D : ℕ → Set ℕ} (s : ∀ ⦃i j⦄, i < j → ∀ a ∈ D i, ∀ b ∈ D j, a < b)
      ⦃i j k⦄ (a : k ∈ D i) (b : k ∈ D j) : i = j := by
    rcases lt_trichotomy i j with l | e | l
    · exact (lt_irrefl _ (s l _ a _ b)).elim
    · exact e
    exact (lt_irrefl _ (s l _ b _ a)).elim
  refine ⟨⟨A,fun i => fs _ _,fun i => ns _ _,@sep,?_⟩,?_⟩
  · intro X
    change weight u X ≠ ∞ ↔ weight v (⋃ i ∈ X, A i) ≠ ∞
    rw [weight_rows v (a := A) (unique (@sep))]
    constructor
    · intro fin
      have sum : (∑' i, X.indicator (fun n => weight v (A n)) i) ≤
          ∑' i, (X.indicator (fun n => (u n : ℝ≥0∞)) i + (ε i : ℝ≥0∞)) := by
        apply ENNReal.tsum_le_tsum
        intro i
        by_cases m : i ∈ X
        · rw [indicator_of_mem m,indicator_of_mem m]
          exact hi _ _
        rw [indicator_of_notMem m]
        exact bot_le
      rw [ENNReal.tsum_add] at sum
      exact ne_of_lt (sum.trans_lt (ENNReal.add_lt_top.mpr
        ⟨lt_top_iff_ne_top.mpr fin,fe.trans ENNReal.one_lt_top⟩))
    intro fin
    refine ne_of_lt (lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr fin))
    apply ENNReal.tsum_le_tsum
    intro i
    by_cases m : i ∈ X
    · rw [indicator_of_mem m,indicator_of_mem m]
      exact (ws _ _).le
    rw [indicator_of_notMem m]
    exact bot_le
  intro small
  have sub : (⋃ i ∈ (univ : Set ℕ), B i) ⊆ (⋃ i, A i)ᶜ := by
    intro k m h
    obtain ⟨i,_,x⟩ := mem_iUnion₂.mp m
    obtain ⟨j,y⟩ := mem_iUnion.mp h
    rcases lt_or_ge j i with l | l
    · exact lt_irrefl _ ((ls j _ _ y).2.trans_le ((mono.monotone l).trans (lg i _ _ x).1))
    have rle : r i (f i) ≤ r j (f j) := by
      rcases l.eq_or_lt with e | e
      · rw [e]
      exact (rf i).le.trans ((mono.monotone e).trans (lr j).le)
    exact lt_irrefl _ ((lg i _ _ x).2.trans_le (rle.trans (ls j _ _ y).1))
  have fin : weight v (⋃ i ∈ (univ : Set ℕ), B i) ≠ ∞ :=
    (summableIdeal v).subset_small small (fun _ m => sub m)
  rw [weight_rows v (a := B) (unique (@gb))] at fin
  simp only [indicator_univ] at fin
  exact fin (top_unique (((summable_proper v).mp pv).ge.trans
    (ENNReal.tsum_le_tsum fun i => (wg i (f i)).le)))

end InfinitaryCombinatorics.SetIdeal
