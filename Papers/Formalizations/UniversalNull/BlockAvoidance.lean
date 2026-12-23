import Formalizations.UniversalNull.FixedSections
import Formalizations.UniversalNull.RandomEvents

/-! Simultaneous avoidance. Work with one new coordinate and an arbitrary
measurable condition on the complementary block. Countable tests suffice
even if that condition is chosen after the base point. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace
open scoped symmDiff

variable {X Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {L : Filter X} [CountableInterFilter L]
    (μ : Measure Ω) (ν : Measure Z) [IsFiniteMeasure ν] [CountablyGenerated Z]

def tol (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

def Hits (L : Filter X) (μ : Measure Ω) (C : X → Set Ω) (S : X → Set Ω) :=
  ∀ᶠ x in L, (∀ᵐ y ∂μ, y ∈ S x → y ∉ C x) → ∀ᵐ y ∂μ, y ∉ S x

omit [CountablyGenerated Z] in
theorem approximate_inter (K D B : Set Z) :
    ν.real (K ∩ D) ≤ ν.real (K ∩ B) + ν.real (B ∆ D) := by
  have sub : K ∩ D ⊆ (K ∩ B) ∪ (B ∆ D) := by
    intro y h
    by_cases b : y ∈ B
    · exact Or.inl ⟨h.1,b⟩
    exact Or.inr (mem_symmDiff.mpr (Or.inr ⟨h.2,b⟩))
  exact (measureReal_mono sub).trans (measureReal_union_le _ _)

theorem block_avoid (C : X → Set Ω) (K : X → Ω → Set Z)
    (hits : ∀ B : Set Z, MeasurableSet B → ∀ n,
      Hits L μ C (fun x => {y | tol n < ν.real (K x y ∩ B)})) :
    ∀ᶠ x in L, ∀ D : Set Z, MeasurableSet D →
      (∀ᵐ y ∂μ, y ∈ C x → ∀ᵐ z ∂ν, z ∈ K x y → z ∉ D) →
        ∀ᵐ y ∂μ, ∀ᵐ z ∂ν, z ∈ K x y → z ∉ D := by
  obtain ⟨B,mB,dense⟩ := FixedSections.tests ν
  filter_upwards [eventually_countable_forall.mpr (fun i =>
    eventually_countable_forall.mpr (fun n => hits (B i) (mB i) n))] with x hx
  intro D mD bad
  have small (n) : ∀ᵐ y ∂μ, ν.real (K x y ∩ D) ≤ tol n + tol n := by
    have pos : 0 < tol n := by unfold tol; positivity
    obtain ⟨i,hi⟩ := dense D mD _ (ENNReal.ofReal_pos.mpr pos)
    have err : ν.real (B i ∆ D) < tol n := by
      have ht := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hi
      rwa [ENNReal.toReal_ofReal pos.le] at ht
    have avoid : ∀ᵐ y ∂μ, y ∉ {y | tol n < ν.real (K x y ∩ B i)} := by
      apply hx i n
      filter_upwards [bad] with y hy
      intro large hit
      have hzero : ν (K x y ∩ D) = 0 :=
        compl_mem_ae_iff.mp ((hy hit).mono fun _ h u => h u.1 u.2)
      have le := approximate_inter ν (K x y) (B i) D
      rw [(measureReal_eq_zero_iff).mpr hzero,zero_add,symmDiff_comm D] at le
      exact (lt_of_le_of_lt le err).not_ge (le_of_lt large)
    filter_upwards [avoid] with y hy
    exact (approximate_inter ν _ _ _).trans (add_le_add (not_lt.mp hy) err.le)
  filter_upwards [eventually_countable_forall.mpr small] with y hy
  have zero : ν (K x y ∩ D) = 0 := by
    apply (measureReal_eq_zero_iff).mp
    by_contra no
    have pos := lt_of_le_of_ne measureReal_nonneg (Ne.symm no)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos pos)
    have le := hy n
    unfold tol at le
    linarith
  exact (show ∀ᵐ z ∂ν, z ∉ K x y ∩ D from compl_mem_ae_iff.mpr zero).mono fun _ h a b => h ⟨a,b⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
