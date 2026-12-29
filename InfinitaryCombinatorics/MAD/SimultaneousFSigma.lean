import InfinitaryCombinatorics.MAD.ActiveGenerators
import InfinitaryCombinatorics.MAD.BlockPresentation
import InfinitaryCombinatorics.MAD.ModuloPseudo

/-!
# One ordinary family and all its positive subfamilies

The same family is used for every admissible Fσ ideal. Its positive
members are always maximal modulo that ideal. They can be finite,
precisely when finitely many original members cover the ground set
modulo the ideal.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal
open PcfProject.Ideal (finiteSet)

variable {A : Set (Set ℕ)} {J : SetIdeal ℕ}

/-- The member witnessing a refinement must itself be J-positive. -/
def SimultaneousFSigma (A : Set (Set ℕ)) : Prop :=
  R0.AlmostDisjoint A ∧ ∀ J : SetIdeal ℕ, Admissible J → FSigma J →
    ∀ X : Set ℕ, Positive (generatedMod J A) X → ∃ a ∈ A, Positive J a ∧ a ⊆ X

namespace SimultaneousFSigma

theorem ordinary (h : SimultaneousFSigma A) : CompletelySeparable A := by
  refine ⟨h.1,fun X pos => ?_⟩
  have hj : Admissible (finiteSet ℕ) :=
    ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩
  have hx : Positive (generatedMod (finiteSet ℕ) A) X := by
    rw [generatedMod_fin]
    exact pos
  obtain ⟨a,ha,_,sub⟩ := h.2 _ hj finiteSet_presentation.fsigma X hx
  exact ⟨a,ha,sub⟩

theorem maximal (h : SimultaneousFSigma A) (hj : Admissible J) (hf : FSigma J) :
    MaximalMod J {a ∈ A | Positive J a} := by
  apply (adMod_active hj h.1.2).maximalMod_of_refines
  intro X pos
  rw [generatedMod_active] at pos
  obtain ⟨a,ha,pa,sub⟩ := h.2 _ hj hf X pos
  exact ⟨a,⟨ha,pa⟩,sub⟩

theorem laflamme (h : SimultaneousFSigma A) : Laflamme A := by
  refine laflamme_iff.mpr fun J hj hf small => ?_
  obtain ⟨a,ha,_⟩ := (h.maximal hj hf).2 univ hj.1
  exact ha.2 (small _ ha.1)

theorem complete (h : SimultaneousFSigma A) (hj : Admissible J) (hf : FSigma J)
    (hi : {a ∈ A | Positive J a}.Infinite) :
    CompletelySeparableMod J {a ∈ A | Positive J a} := by
  refine ⟨hi,h.maximal hj hf,fun X pos => ?_⟩
  rw [generatedMod_active] at pos
  obtain ⟨a,ha,pa,sub⟩ := h.2 _ hj hf X pos
  exact ⟨a,⟨ha,pa⟩,sub⟩

/-- This criterion also applies to targets smaller than the ground set. -/
theorem support_finite_iff (h : SimultaneousFSigma A) (hj : Admissible J) (hf : FSigma J)
    (X : Set ℕ) :
    (supportMod J A X).Finite ↔
      ∃ F : Set (Set ℕ), F.Finite ∧ F ⊆ A ∧ J.Small (· ∈ (X \ ⋃₀ F : Set ℕ)) := by
  have e := (h.maximal hj hf).generatedMod_small_iff X
  rw [generatedMod_active,supportMod_active,generatedMod_small] at e
  exact e.symm

theorem active_finite_iff (h : SimultaneousFSigma A) (hj : Admissible J) (hf : FSigma J) :
    {a ∈ A | Positive J a}.Finite ↔
      ∃ F : Set (Set ℕ), F.Finite ∧ F ⊆ A ∧ J.Small (· ∈ (univ \ ⋃₀ F : Set ℕ)) := by
  simpa only [supportMod,univ_inter] using h.support_finite_iff hj hf univ

/-- On a target with infinitely many positive traces there are continuum
many positive members contained literally in the target. -/
theorem many (h : SimultaneousFSigma A) (hj : Admissible J) (hf : FSigma J)
    {X : Set ℕ} (inf : (supportMod J A X).Infinite) :
    #{a ∈ A | Positive J a ∧ a ⊆ X} = 𝔠 := by
  have active : {a ∈ A | Positive J a}.Infinite := by
    apply inf.mono
    exact fun _ ha => ⟨ha.1,fun hs => ha.2 (J.subset_small hs fun _ hx => hx.2)⟩
  have pos : Positive (generatedMod J {a ∈ A | Positive J a}) X := by
    rw [generatedMod_active]
    exact fun hs => inf ((h.support_finite_iff hj hf X).mpr ((generatedMod_small J A X).mp hs))
  have eq : {a ∈ A | Positive J a ∧ a ⊆ X} =
      {a ∈ {a ∈ A | Positive J a} | a ⊆ X} := by
    ext a
    exact and_assoc.symm
  rw [eq]
  exact (h.complete hj hf active).many hj pos

end SimultaneousFSigma
end InfinitaryCombinatorics.MADTheory
