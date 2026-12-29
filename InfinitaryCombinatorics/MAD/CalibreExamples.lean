import InfinitaryCombinatorics.MAD.CalibreExtensions
import InfinitaryCombinatorics.MAD.CalibreSpectrum
import InfinitaryCombinatorics.Filters.SummableSpectrum

/-!
# Calibre examples and separation from ordinary AD ideals

Over an admissible Fσ P-ideal, subfamilies of a maximal family realize
all infinite cardinal cutoffs up to the continuum. When the base is tall,
a countable subfamily gives a tall Fσ predecessor outside the P-ideals.
This predecessor is absent from every positive restriction of every
ordinary almost disjoint ideal.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)}

/-- Realize a prescribed cut in the calibre spectrum, including a singular cut. -/
theorem exists_calibre_cut (hf : FSigma J) (hj : Admissible J) (hp : PIdeal J)
    {θ : Cardinal.{0}} (inf : ℵ₀ ≤ θ) (size : θ ≤ 𝔠) :
    ∃ B : Set (Set ℕ), #B = θ ∧ ADMod J B ∧ Admissible (generatedMod J B) ∧
      ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (ModFinCalibre (generatedMod J B) κ ↔ θ < κ) := by
  obtain ⟨M,hm,card⟩ := exists_continuum_maximalMod_of_fsigma hf hj
  obtain ⟨B,sub,eq⟩ := le_mk_iff_exists_subset.mp (size.trans_eq card.symm)
  have ad : ADMod J B :=
    ⟨fun a h => hm.1.1 a (sub h),fun a h b k => hm.1.2 a (sub h) b (sub k)⟩
  have many : B.Infinite := infinite_coe_iff.mp (aleph0_le_mk_iff.mp (inf.trans_eq eq.symm))
  refine ⟨B,eq,ad,generatedMod_admissible hj (ad.generatedMod_proper many),fun κ hk => ?_⟩
  rw [ad.modFinCalibre_generatedMod_iff hj hp hk,eq]

/-- The reduction into the generalized AD ideal is the identity on ℕ. -/
theorem ADMod.tall_calibre_predecessor (ha : ADMod J A) (many : A.Infinite)
    (hf : FSigma J) (hj : Admissible J) (hp : PIdeal J) (tall : Tall J) :
    ∃ K : SetIdeal ℕ, Admissible K ∧ Tall K ∧ FSigma K ∧ ModFinCalibre K ℵ₁ ∧
      ¬ PIdeal K ∧ KatetovBlass K (generatedMod J A) ∧
      ∀ D : Set (Set ℕ), ADFamily D → ∀ Z : Set ℕ, ¬ InIdeal D Z →
        ¬ Katetov K ((generatedIdeal D).localize (· ∈ Z)) := by
  obtain ⟨B,sub,count,inf⟩ := many.exists_subset_countable_infinite
  have ad : ADMod J B :=
    ⟨fun a h => ha.1 a (sub h),fun a h b k => ha.2 a (sub h) b (sub k)⟩
  have adm := generatedMod_admissible hj (ad.generatedMod_proper inf)
  have high : Tall (generatedMod J B) := by
    intro s hs
    obtain ⟨t,inc,large,small⟩ := tall s hs
    exact ⟨t,inc,large,le_generatedMod J B _ small⟩
  have cal : ModFinCalibre (generatedMod J B) ℵ₁ :=
    (ad.modFinCalibre_generatedMod_iff hj hp aleph0_lt_aleph_one.le).mpr
      (lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr count))
  have le : PcfProject.Ideal.Le (generatedMod J B) (generatedMod J A) :=
    generatedMod_le_iff.mpr ⟨le_generatedMod J A,fun _ h => generatedMod_mem J (sub h)⟩
  refine ⟨_,adm,high,fsigma_generatedMod_of_countable hf count,cal,
    ad.not_pIdeal_generatedMod hj inf,KatetovBlass.of_le le,?_⟩
  intro D hd Z hz red
  exact (calibre_predecessors_of_ad hd hz adm cal).1.mp red high

/-- A concrete supply of bases comes from tall summable ideals.
The maximal family can have size continuum. -/
theorem exists_maximalMod_calibre_separation :
    ∃ (I : SetIdeal ℕ) (M : Set (Set ℕ)) (K : SetIdeal ℕ),
      Admissible I ∧ FSigma I ∧ PIdeal I ∧ Tall I ∧ MaximalMod I M ∧ #M = 𝔠 ∧
      Admissible K ∧ Tall K ∧ FSigma K ∧ ModFinCalibre K ℵ₁ ∧ ¬ PIdeal K ∧
      KatetovBlass K (generatedMod I M) ∧
      ∀ D : Set (Set ℕ), ADFamily D → ∀ Z : Set ℕ, ¬ InIdeal D Z →
        ¬ Katetov K ((generatedIdeal D).localize (· ∈ Z)) := by
  obtain ⟨w,good,_⟩ := summable_spectrum
  obtain ⟨_,_,_,proper,tall⟩ := good ∅
  have hf := summable_fsigma (w ∅)
  have hj := summable_admissible (w ∅) ((summable_proper _).mp proper)
  have hp := summable_pIdeal (w ∅)
  obtain ⟨M,hm,card⟩ := exists_continuum_maximalMod_of_fsigma hf hj
  have many : M.Infinite :=
    infinite_coe_iff.mp (aleph0_le_mk_iff.mp (aleph0_lt_continuum.le.trans_eq card.symm))
  obtain ⟨K,hK⟩ := hm.1.tall_calibre_predecessor many hf hj hp tall
  exact ⟨_,M,K,hj,hf,hp,tall,hm,card,hK⟩

end InfinitaryCombinatorics.MADTheory
