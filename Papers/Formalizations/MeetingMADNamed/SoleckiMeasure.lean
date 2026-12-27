import Formalizations.MeetingMADNamed.NamedDescriptive
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Haar-half clopens and tallness of Solecki's actual ideal

The measure is the literal product of the equal two-point measures.
The finite cylinder computation connects the extensional finite code
carrier with the standard measure-half clopen carrier.
-/

namespace Formalizations.MeetingMAD

open Set InfinitaryCombinatorics MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

def fairBitMeasure : Measure Bool :=
  (1/2 : ℝ≥0∞) • Measure.dirac false + (1/2 : ℝ≥0∞) • Measure.dirac true

instance fairBitProbability : IsProbabilityMeasure fairBitMeasure := by
  constructor
  simp [fairBitMeasure]
  rw [← two_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by simp)

theorem fairBit_singleton (b : Bool) : fairBitMeasure {b} = 1/2 := by
  cases b <;> simp [fairBitMeasure,Measure.smul_apply]

def fairCantorMeasure : Measure CantorPoint :=
  Measure.infinitePi (fun _ : ℕ => fairBitMeasure)

instance fairCantorProbability : IsProbabilityMeasure fairCantorMeasure := by
  unfold fairCantorMeasure
  infer_instance

/-- A single prefix cylinder has its exact uniform product probability. -/
theorem fairCantor_single_prefix (n : ℕ) (z : Fin n → Bool) :
    fairCantorMeasure (cylinder n {z}) = (1/2 : ℝ≥0∞)^n := by
  classical
  let b : ℕ → Bool := fun i => if hi : i < n then z ⟨i,hi⟩ else false
  have he : cylinder n {z} = (↑(Finset.range n) : Set ℕ).pi (fun i => ({b i} : Set Bool)) := by
    ext x
    constructor
    · intro hx
      change (fun i : Fin n => x i.val) ∈ ({z} : Finset (Fin n → Bool)) at hx
      have hx' := Finset.mem_singleton.mp hx
      intro i hi
      have hi' := Finset.mem_range.mp hi
      change x i = b i
      simpa [b,hi'] using congrFun hx' ⟨i,hi'⟩
    · intro hx
      change (fun i : Fin n => x i.val) ∈ ({z} : Finset (Fin n → Bool))
      apply Finset.mem_singleton.mpr
      funext i
      have h := hx i.val (Finset.mem_range.mpr i.isLt)
      change x i.val = b i.val at h
      simpa [b,i.isLt] using h
  rw [he,fairCantorMeasure,Measure.infinitePi_pi]
  · simp [fairBit_singleton]
  · intro i hi
    exact measurableSet_singleton _

theorem fairCantor_finite_prefix (n : ℕ) (T : Finset (Fin n → Bool)) :
    fairCantorMeasure (cylinder n T) = (T.card : ℝ≥0∞) * (1/2 : ℝ≥0∞)^n := by
  classical
  have he : cylinder n T = ⋃ z ∈ T, cylinder n {z} := by
    ext x
    simp [cylinder]
  have hd : Set.PairwiseDisjoint (↑T : Set (Fin n → Bool)) (fun z => cylinder n {z}) := by
    intro a ha b hb hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' := Finset.mem_singleton.mp hx
    have hy' := Finset.mem_singleton.mp hy
    exact hne (hx'.symm.trans hy')
  rw [he,measure_biUnion_finset hd]
  · simp [fairCantor_single_prefix,nsmul_eq_mul]
  · intro z hz
    exact (cylinder_isClopen n {z}).isOpen.measurableSet

theorem fairCode_half_iff (n k : ℕ) :
    (k : ℝ≥0∞) * (1/2 : ℝ≥0∞)^n = 1/2 ↔ 2*k = 2^n := by
  have hfin : (k : ℝ≥0∞) * (1/2 : ℝ≥0∞)^n ≠ ⊤ := by finiteness
  have hfin' : (1/2 : ℝ≥0∞) ≠ ⊤ := by finiteness
  rw [← ENNReal.toReal_eq_toReal_iff' hfin hfin']
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast]
  have hhalf : (1/2 : ℝ≥0∞).toReal = (1/2 : ℝ) := by norm_num
  rw [hhalf]
  rw [one_div_pow]
  have hpow : (2 : ℝ)^n ≠ 0 := by positivity
  constructor
  · intro h
    field_simp [hpow] at h
    have hh : (2 : ℝ)*k = 2^n := by simpa [mul_comm] using h
    exact_mod_cast hh
  · intro h
    have h' : (2 : ℝ)*k = 2^n := by exact_mod_cast h
    field_simp [hpow]
    simpa [mul_comm] using h'

theorem fairCantor_cylinder_half (n : ℕ) (T : Finset (Fin n → Bool)) :
    fairCantorMeasure (cylinder n T) = 1/2 ↔ 2*T.card = 2^n := by
  rw [fairCantor_finite_prefix]
  exact fairCode_half_iff _ _

theorem halfClopen_measure (C : HalfClopen) : fairCantorMeasure C.val = 1/2 := by
  obtain ⟨n,T,hT,hC⟩ := C.property
  rw [hC]
  exact (fairCantor_cylinder_half n T).2 hT

theorem halfClopen_carrier_iff (C : Set CantorPoint) :
    (∃ (n : ℕ) (T : Finset (Fin n → Bool)), 2*T.card = 2^n ∧ C = cylinder n T) ↔
      IsClopen C ∧ fairCantorMeasure C = 1/2 := by
  constructor
  · rintro ⟨n,T,hT,rfl⟩
    exact ⟨cylinder_isClopen n T,(fairCantor_cylinder_half n T).2 hT⟩
  · rintro ⟨hC,hm⟩
    obtain ⟨n,T,hT⟩ := clopen_exists_finite_prefix C hC
    refine ⟨n,T,?_ ,hT⟩
    rw [← fairCantor_cylinder_half,← hT]
    exact hm

/-- An infinite family of half-clopens has an infinite subfamily all
containing the same point. This is ordinary tallness of Solecki's ideal. -/
theorem soleckiIdeal_tall : soleckiIdeal.Tall := by
  classical
  intro S hS
  let a : ℕ ↪ S := hS.natEmbedding S
  let U : ℕ → Set CantorPoint := fun n => ⋃ m ≥ n, (a m).val.val
  have hanti : Antitone U := by
    intro n m hnm x hx
    obtain ⟨i,hi,hx'⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨i,hnm.trans hi,hx'⟩
  have hmeas (n : ℕ) : MeasurableSet (U n) :=
    MeasurableSet.iUnion (fun m => MeasurableSet.iUnion
      (fun _ => (halfClopen_isClopen (a m).val).isOpen.measurableSet))
  have hlow (n : ℕ) : (1/2 : ℝ≥0∞) ≤ fairCantorMeasure (U n) := by
    rw [← halfClopen_measure (a n).val]
    exact measure_mono (fun x hx => Set.mem_iUnion₂.mpr ⟨n,le_rfl,hx⟩)
  have hlim : fairCantorMeasure (⋂ n, U n) = ⨅ n, fairCantorMeasure (U n) :=
    hanti.measure_iInter (fun n => (hmeas n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩
  have hpos : (1/2 : ℝ≥0∞) ≤ fairCantorMeasure (⋂ n, U n) := by
    rw [hlim]
    exact le_iInf hlow
  have hnon : (⋂ n, U n).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty] at hpos
    norm_num at hpos
  obtain ⟨x,hx⟩ := hnon
  let B := {m : ℕ | x ∈ (a m).val.val}
  have hB : B.Infinite := by
    by_contra h
    obtain ⟨M,hM⟩ := (Set.not_infinite.mp h).bddAbove
    have hh := Set.mem_iInter.mp hx (M+1)
    obtain ⟨m,hm,hxm⟩ := Set.mem_iUnion₂.mp hh
    have hle := hM (show m ∈ B from hxm)
    omega
  let f : ℕ → HalfClopen := fun m => (a m).val
  let T := f '' B
  refine ⟨T,?_ ,hB.image (Subtype.val_injective.comp a.injective).injOn,?_⟩
  · rintro _ ⟨m,hm,rfl⟩
    exact (a m).property
  · refine ⟨{x},Set.finite_singleton _,?_⟩
    rintro C ⟨m,hm,rfl⟩
    exact ⟨x,rfl,hm⟩

end

end Formalizations.MeetingMAD

