import InfinitaryCombinatorics.Forcing.MadExhaustion
import InfinitaryCombinatorics.Forcing.RandomReal
import InfinitaryCombinatorics.Forcing.IdealNames
import InfinitaryCombinatorics.Filters.Summable
import InfinitaryCombinatorics.Filters.Borel
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# One random real destroys the harmonic summable ideal

For each dyadic interval read the index of one word from the fair row
of the actual probability law. Use first Borel–Cantelli separately for
each ground-model small set. The words at distinct lengths need not
be independent. This is the random part of Brendle–Guzmán–Hrušák–
Raghavan, *Combinatorial properties of MAD families*, Proposition 50.
-/

namespace InfinitaryCombinatorics.Forcing.Random
open Set SetIdeal Filter MeasureTheory Invariants.Cichon
open scoped ENNReal NNReal Classical

/-- Boolean form of the first Borel–Cantelli lemma for events on a
specified set of indices. -/
theorem finiteOn_of_sum {X : Type} [MeasurableSpace X] {μ : Measure X}
    {E : ℕ → Set X} (m : ∀ n, MeasurableSet (E n))
    {s : Set ℕ} (h : (∑' i, s.indicator (fun n => μ (E n)) i) ≠ ∞) :
    finiteOn (fun n => value μ (E n)) s = ⊤ := by
  let G := fun i => if i ∈ s then E i else ∅
  have z : μ (⋂ k : ℕ, ⋃ i ≥ k, G i) = 0 := by
    rw [show (⋂ k : ℕ, ⋃ i ≥ k, G i) = limsup G atTop from
      limsup_eq_iInf_iSup_of_nat.symm]
    apply measure_limsup_atTop_eq_zero
    convert h using 2
    funext i
    by_cases hi : i ∈ s <;> simp [G,hi]
  have null : μ (Hits.recur E s) = 0 := by
    apply measure_mono_null _ z
    intro x h
    refine mem_iInter.mpr fun k => ?_
    obtain ⟨i,⟨hi,ge⟩,v⟩ := mem_iUnion₂.mp (mem_iInter.mp h k)
    exact mem_iUnion₂.mpr ⟨i,le_of_not_gt ge,by simpa only [G,if_pos hi] using v⟩
  let w := fun n => value μ (E n)
  have eq := (value_bot (μ := μ) (Hits.measurable_recur m s)).mpr null
  rw [Hits.value_recur μ m (p := ⊤) (v := w) (fun _ => (top_inf_eq _).symm)] at eq
  have e : meetValue w s = ⊥ := (top_inf_eq _).symm.trans eq
  rw [finiteOn_eq]
  exact (congrArg (fun q : Completion (Poset μ) => qᶜ) e).trans compl_bot

namespace Harmonic

noncomputable def mass (i : ℕ) : ℝ≥0 := ((i : ℝ≥0)+1)⁻¹
noncomputable abbrev ideal := summableIdeal mass

theorem mass_eq (i : ℕ) : (mass i : ℝ≥0∞) = ((i+1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [mass,ENNReal.coe_inv (by positivity)]
  simp

theorem tall : Tall ideal := by
  refine (summable_tall_iff mass).mpr fun ε e => ?_
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr e.ne')
  refine ⟨n,fun i hi => ?_⟩
  rw [mass_eq,ENNReal.inv_le_iff_inv_le]
  exact hn.le.trans (Nat.cast_le.mpr (hi.trans (Nat.le_succ _)))

noncomputable def index (n : ℕ) : (Fin n → Bool) ≃ Fin (2^n) :=
  Fintype.equivFinOfCardEq (by simp)

def bits (n : ℕ) (x : ℕ → Bool) (i : Fin n) : Bool := x (Nat.pair 0 i)

noncomputable def pick (n : ℕ) (x : ℕ → Bool) : ℕ :=
  2^n + (index n (bits n x)).val

theorem band (n : ℕ) (x : ℕ → Bool) : 2^n ≤ pick n x ∧ pick n x < 2^(n+1) := by
  unfold pick
  rw [pow_succ,mul_two]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (Fin.isLt _) _⟩

theorem level {m n : ℕ} {x y : ℕ → Bool} (h : pick m x = pick n y) :
    m = n ∧ bits m x = bits m y := by
  have uq (i j : ℕ) (a b : ℕ → Bool) (e : pick i a = pick j b) : j ≤ i :=
    le_of_not_gt fun lt => (band i a).2.not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 2) lt).trans ((band j b).1.trans_eq e.symm))
  have mn := le_antisymm (uq n m y x h.symm) (uq m n x y h)
  subst n
  exact ⟨rfl,(index m).injective (Fin.ext (Nat.add_left_cancel h))⟩

def event (i : ℕ) := {x : ℕ → Bool | ∃ n, pick n x = i}

theorem measurable (i : ℕ) : MeasurableSet (event i) := by
  rcases (event i).eq_empty_or_nonempty with h | ⟨x,n,e⟩
  · rw [h];exact MeasurableSet.empty
  have eq : event i = ⋂ j : Fin n, {y : ℕ → Bool | y (Nat.pair 0 j) = x (Nat.pair 0 j)} := by
    ext y
    refine ⟨?_,fun hy => ⟨n,?_⟩⟩
    · rintro ⟨m,f⟩
      exact mem_iInter.mpr fun j => congrFun (level (e.trans f.symm)).2.symm j
    have hb : bits n y = bits n x := funext fun j => mem_iInter.mp hy j
    rw [pick,hb]
    exact e
  rw [eq]
  exact MeasurableSet.iInter fun j => (measurable_pi_apply (X := fun _ : ℕ => Bool) (Nat.pair 0 j))
    (measurableSet_singleton (x (Nat.pair 0 j)))

theorem estimate (i : ℕ) : law (event i) ≤ 2 * (mass i : ℝ≥0∞) := by
  rcases (event i).eq_empty_or_nonempty with h | ⟨x,n,e⟩
  · rw [h,measure_empty];exact zero_le
  let f : Fin n ↪ ℕ := ⟨fun j => Nat.pair 0 j, fun _ _ he =>
    Fin.ext (Nat.pair_eq_pair.mp he).2⟩
  have bound : law (event i) ≤ (2⁻¹ : ℝ≥0∞)^n := by
    refine (measure_mono (μ := law) (t := Set.pi (↑(Finset.univ.map f))
      (fun j => {x j})) ?_).trans ?_
    · rintro y ⟨m,hm⟩ j hj
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
      exact congrFun (level (e.trans hm.symm)).2.symm k
    have fair (k : Fin n) : coin (f k) {x (f k)} = (2⁻¹ : ℝ≥0∞) := by
      rw [show f k = Nat.pair 0 k from rfl,row_probability]
      cases x (Nat.pair 0 k) <;> norm_num [chance]
    unfold law
    rw [Measure.infinitePi_pi coin (fun _ _ => measurableSet_singleton _),Finset.prod_map]
    simp [fair]
  have hi : i + 1 ≤ 2^(n+1) := e ▸ (band n x).2
  have hcast : ((i+1 : ℕ) : ℝ≥0∞) ≤ 2^(n+1) := by exact_mod_cast hi
  refine bound.trans ?_
  rw [mass_eq,← ENNReal.inv_pow]
  calc
    _ = (2 : ℝ≥0∞) * (2^(n+1) : ℝ≥0∞)⁻¹ := by
      rw [pow_succ,ENNReal.mul_inv (by simp) (by simp),mul_left_comm,
        ENNReal.mul_inv_cancel (by simp) (by simp),mul_one]
    _ ≤ _ := mul_le_mul' le_rfl (ENNReal.inv_le_inv' hcast)

noncomputable def name (i : ℕ) : Algebra := value law (event i)

theorem infinite : InfiniteName name := by
  intro k
  have eq : (⋃ i ≥ k, event i) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion₂.mpr ⟨pick k x,(Nat.lt_two_pow_self).le.trans (band k x).1,k,rfl⟩
  have v := congrArg (value law) eq
  rw [value_top,value_union (fun i => MeasurableSet.iUnion fun _ => measurable i)] at v
  refine Eq.trans ?_ v
  refine iSup_congr fun i => ?_
  have bot : value law ∅ = ⊥ := (value_bot MeasurableSet.empty).mpr measure_empty
  by_cases hk : k ≤ i <;> simp [hk,name,bot]

theorem avoid {s : Set ℕ} (h : ideal.Small (· ∈ s)) : finiteOn name s = ⊤ := by
  refine finiteOn_of_sum measurable (ne_top_of_le_ne_top
    (b := 2 * ∑' i, s.indicator (fun n => (mass n : ℝ≥0∞)) i) ?_ ?_)
  · exact ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (show (∑' i, s.indicator (fun n => (mass n : ℝ≥0∞)) i) ≠ ∞ from h)
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  by_cases hn : n ∈ s
  · rw [indicator_of_mem hn,indicator_of_mem hn];exact estimate n
  simp [hn]

theorem admissible : Admissible ideal := by
  constructor
  · intro h
    have a := avoid (s := univ) h
    have eq : checkSubset Algebra univ = ⊤ := by ext; simp [checkSubset]
    rw [finiteOn_eq,meetValue,eq,inf_top_eq,infiniteValue_iff.mpr infinite,compl_top] at a
    exact bot_ne_top a
  intro x
  change weight mass {x} ≠ ∞
  rw [weight_singleton];exact ENNReal.coe_ne_top

theorem fsigma :
    ∃ F : ℕ → Set (ℕ → Bool), (∀ n, IsClosed (F n)) ∧ codes ideal = ⋃ n, F n :=
  (weight_submeasure mass).fin_fsigma (weight_lsc mass)

end Harmonic
end InfinitaryCombinatorics.Forcing.Random
