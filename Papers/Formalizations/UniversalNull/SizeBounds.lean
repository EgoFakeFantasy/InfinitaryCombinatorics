import Formalizations.UniversalNull.ChargedJoins

/-! Cardinal bounds with continuum as the coding cardinal. CH is
needed only to identify this cardinal with the first uncountable one.
No density assumption about products with random forcing is used. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]

open Cardinal

open Relative MeasurableSpace
variable {ι : Type u}

theorem size_countable {I : Type} [Countable I] {A : Type u} (h : #A ≤ 𝔠) :
    #(I → A) ≤ 𝔠 := by
  rw [mk_arrow]
  have le : Cardinal.lift.{u} #I ≤ ℵ₀ := by
    simpa using Cardinal.lift_le.mpr (mk_le_aleph0_iff.mpr (inferInstance : Countable I))
  have h' : Cardinal.lift.{0} #A ≤ 𝔠 := by simpa using h
  exact (power_le_power_right h').trans ((power_le_power_left
    ((aleph0_pos.trans aleph0_lt_continuum).ne') le).trans_eq continuum_power_aleph0)

theorem size_prod {A B : Type u} (a : #A ≤ 𝔠) (b : #B ≤ 𝔠) : #(A × B) ≤ 𝔠 := by
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' a b).trans_eq (Cardinal.mul_eq_self aleph0_lt_continuum.le)

theorem size_finset (h : #ι ≤ 𝔠) : #(Finset ι) ≤ 𝔠 := by
  rcases finite_or_infinite ι with h|h'
  · exact (mk_le_aleph0_iff.mpr inferInstance).trans aleph0_lt_continuum.le
  rw [mk_finset_of_infinite]
  exact h

theorem Charged.size (h : Charged M) (p : ι → M) (small : #ι ≤ 𝔠)
    (dense : ∀ x, x ≠ ⊥ → ∃ i, p i ≠ ⊥ ∧ p i ≤ x) : #M ≤ 𝔠 := by
  classical
  let f (w : ℕ → Finset ι) := ⨆ n, (w n).sup p
  have onto : Function.Surjective f := by
    intro x
    let I := {i : ι // p i ≤ x}
    let a : I → M := fun i => p i.val
    have cover : (⨆ i, a i) = x := by
      refine le_antisymm (iSup_le fun i => i.property) ?_
      rw [← disjoint_compl_right_iff,disjoint_iff]
      by_contra ne
      obtain ⟨i,n,l⟩ := dense _ ne
      have b : p i ≤ ⨆ j, a j := le_iSup a ⟨i,l.trans inf_le_left⟩
      exact n (bot_unique ((le_inf b (l.trans inf_le_right)).trans inf_compl_eq_bot.le))
    obtain ⟨w,e⟩ := h.countable_join a
    refine ⟨fun n => (w n).image Subtype.val,?_⟩
    exact Eq.trans (iSup_congr fun n => Finset.sup_image (w n) Subtype.val p) (e.trans cover)
  exact (mk_le_of_surjective onto).trans (size_countable (size_finset small))

theorem size_extension {Ω : Type} [MeasurableSpace Ω] [CountablyGenerated Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : #M ≤ 𝔠) :
    #(Extension μ M) ≤ 𝔠 := by
  have e : Function.Injective (fun v => cuts μ (present μ M v)) := by
    intro v w eq
    apply (present μ M).injective
    exact (decode_cuts μ _).symm.trans ((congrArg (decoded μ) eq).trans (decode_cuts μ _))
  exact (mk_le_of_injective e).trans (size_countable h)

theorem size_product {R : Type u} [CompleteBooleanAlgebra R]
    {l : CompleteLatticeHom R M} {r : CompleteLatticeHom R N}
    (c : Columns l r) (h : Charged (ProductBA l r)) (m : #M ≤ 𝔠) (n : #N ≤ 𝔠) :
    #(ProductBA l r) ≤ 𝔠 := by
  apply h.size (fun z : M × N => c.left z.1 ⊓ c.right z.2) (size_prod m n)
  intro v nv
  obtain ⟨x,y,g,k⟩ := c.dense v nv
  exact ⟨(x,y),g,k⟩


theorem size_pi {I : Type} [Countable I] {A : I → Type u} (h : ∀ i, #(A i) ≤ 𝔠) :
    #(∀ i, A i) ≤ 𝔠 := by
  rw [mk_pi]
  refine (Cardinal.prod_le_prod _ (fun _ => 𝔠) h).trans ?_
  rw [Cardinal.prod_const]
  have le : Cardinal.lift.{u} #I ≤ ℵ₀ := by
    simpa using Cardinal.lift_le.mpr (mk_le_aleph0_iff.mpr (inferInstance : Countable I))
  simpa using (power_le_power_left (a := 𝔠)
    ((aleph0_pos.trans aleph0_lt_continuum).ne') le).trans_eq continuum_power_aleph0

theorem size_sigma {A : ι → Type u} (s : #ι ≤ 𝔠) (t : ∀ i, #(A i) ≤ 𝔠) :
    #(Σ i, A i) ≤ 𝔠 := by
  rw [mk_sigma]
  exact (sum_le_mk_mul_iSup _).trans ((mul_le_mul' s (ciSup_le' t)).trans_eq
    (Cardinal.mul_eq_self aleph0_lt_continuum.le))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
