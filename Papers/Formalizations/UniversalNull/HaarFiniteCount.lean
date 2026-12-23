import Formalizations.UniversalNull.FiniteCubes

/-! Measure the disjoint prefix cells directly, using the product
law of the fair bits. This identifies the numerical test of CantorMass
with a dyadic bound in the original Haar measure. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

theorem reads_at_later {W : Window} {n : ℕ} (d : ReadsAt W n) {m : ℕ} (h : n ≤ m) :
    ReadsAt W m := by
  intro x y e
  exact d x y (funext fun i => congrFun e ⟨i.val,i.isLt.trans_le h⟩)

theorem reads_at_some (W : Window) : ∃ n, ReadsAt W n := by
  obtain ⟨j,t⟩ := window_determined W
  exact ⟨j+1,fun x y h => t x y (mem_prefixCell.mp h)⟩

theorem haar_finite_count {W : Window} {n : ℕ} (d : ReadsAt W n) :
    cantorHaar (W : Set Bits) = (Nat.card (WordSet W n) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n := by
  classical
  let J := WordSet W n
  let t (i : J) := restrictBits n ⁻¹' {i.val}
  have c (i : J) : IsClopen (t i) :=
    (isClopen_discrete _).preimage (continuous_pi fun i => continuous_apply i.val)
  have e : (W : Set Bits) = ⋃ i : J, t i := by
    ext x
    refine ⟨fun hx => mem_iUnion.mpr ⟨⟨_,mem_image_of_mem _ hx⟩,rfl⟩,fun hx => ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨y,yw,a⟩ := i.property
    exact (d x y ((show restrictBits n x = i.val from hi).trans a.symm)).mpr yw
  have g : Pairwise (fun i j : J => Disjoint (t i) (t j)) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun x a b =>
      ne (Subtype.ext ((show restrictBits n x = i.val from a).symm.trans b))
  letI := Fintype.ofFinite J
  rw [e,measure_iUnion g (fun i => (c i).isOpen.measurableSet),tsum_fintype]
  have eq (i : J) : cantorHaar (t i) = (2⁻¹ : ℝ≥0∞) ^ n := cantorHaar_prefix _ _
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
  rfl

theorem haar_word_bound {W : Window} {n : ℕ} (d : ReadsAt W n) (k : ℕ) :
    cantorHaar (W : Set Bits) ≤ (2⁻¹ : ℝ≥0∞) ^ k ↔
    2 ^ k * Nat.card (WordSet W n) ≤ 2 ^ n := by
  rw [haar_finite_count d,← ENNReal.inv_pow,← ENNReal.inv_pow,ENNReal.le_inv_iff_mul_le,
    mul_right_comm,ENNReal.mul_inv_le_iff (by simp) (by simp),one_mul,mul_comm]
  norm_cast

variable (U : StandardWorld.{u})

theorem StandardWorld.upper_haar {W : Window} {D A B} {n k : ℕ}
    (d : ReadsAt W n) (a : U.model.IsPowerSetOf D (U.nat k))
    (b : CantorMass.Words_d U.model (U.nat n) (U.win W) A)
    (c : U.model.IsPowerSetOf B (U.nat n)) :
    CantorMass.Upper_d U.pairing D A B ↔ cantorHaar (W : Set Bits) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
  obtain ⟨f,e⟩ := U.cube_size a
  obtain ⟨g,t⟩ := U.word_size d b
  obtain ⟨h,u⟩ := U.cube_size c
  rw [U.upper_count,e,t,u,haar_word_bound d]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
