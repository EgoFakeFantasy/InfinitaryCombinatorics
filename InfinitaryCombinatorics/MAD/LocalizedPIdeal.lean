import InfinitaryCombinatorics.MAD.CommonSeedThreshold
import InfinitaryCombinatorics.MAD.ModuloPMap

/-!
# Exact P-ideal test for a positive restriction of an AD extension

The orthogonality of the generators is only needed to force finite
support. Once the support is finite, remove its entire union to obtain
the exact restriction of the base ideal.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

section
variable {X : Type*} {J : SetIdeal X} {A : Set (Set X)} {Z : Set X}

theorem supportMod_eq_active (J : SetIdeal X) (A : Set (Set X)) (Z : Set X) :
    supportMod J A Z = {a ∈ A | Positive (J.localize (· ∈ Z)) a} := by
  ext a
  change (a ∈ A ∧ Positive J (Z ∩ a)) ↔ a ∈ A ∧ Positive J (a ∩ Z)
  rw [inter_comm]

theorem localize_eq_of_finite_support (fin : (supportMod J A Z).Finite) :
    (generatedMod J A).localize (· ∈ Z) =
      J.localize (· ∈ (Z \ ⋃₀ supportMod J A Z : Set X)) := by
  rw [generatedMod_localize,← generatedMod_active]
  rw [← supportMod_eq_active]
  apply PcfProject.Ideal.ext
  intro S
  let B := supportMod J A Z
  let L := J.localize (· ∈ Z)
  change (generatedMod L B).Small (· ∈ {x | S x}) ↔
    J.Small (fun x => S x ∧ x ∈ Z \ ⋃₀ B)
  rw [generatedMod_small]
  constructor
  · rintro ⟨F,_,sub,hs⟩
    change J.Small (fun x => x ∈ {x | S x} \ ⋃₀ F ∧ x ∈ Z) at hs
    exact J.subset_small hs fun _ m =>
      ⟨⟨m.1,fun h => m.2.2 (sUnion_mono sub h)⟩,m.2.1⟩
  intro hs
  exact ⟨B,fin,Subset.rfl,J.subset_small hs fun _ m => ⟨m.1.1,m.2,m.1.2⟩⟩

end

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Z : Set ℕ}

theorem ADMod.pIdeal_localize_iff (ha : ADMod J A) (hj : Admissible J)
    (pos : Positive J Z) :
    PIdeal ((generatedMod J A).localize (· ∈ Z)) ↔
      (supportMod J A Z).Finite ∧ PIdeal (J.localize (· ∈ (Z \ ⋃₀ supportMod J A Z : Set ℕ))) := by
  constructor
  · intro hp
    have fin : (supportMod J A Z).Finite := by
      rw [supportMod_eq_active]
      apply (ha.localize_active Z).finite_of_pIdeal_generatedMod (hj.localize_positive pos)
      rwa [generatedMod_active,← generatedMod_localize]
    exact ⟨fin,by rwa [← localize_eq_of_finite_support fin]⟩
  rintro ⟨fin,hp⟩
  rwa [localize_eq_of_finite_support fin]

theorem ADMod.not_pIdeal_localize_of_nowhere (ha : ADMod J A) (hj : Admissible J)
    (none : ∀ Y, Positive J Y → ¬ PIdeal (J.localize (· ∈ Y)))
    (pos : Positive (generatedMod J A) Z) :
    ¬ PIdeal ((generatedMod J A).localize (· ∈ Z)) := by
  intro hp
  have live : Positive J Z := fun h => pos (le_generatedMod J A _ h)
  obtain ⟨fin,base⟩ := (ha.pIdeal_localize_iff hj live).mp hp
  exact none _ (fun small => pos ((generatedMod_small J A Z).mpr
    ⟨_,fin,sep_subset _ _,small⟩)) base

end InfinitaryCombinatorics.MADTheory
