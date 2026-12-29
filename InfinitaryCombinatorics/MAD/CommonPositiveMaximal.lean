import InfinitaryCombinatorics.MAD.CommonPositiveMany

/-!
# Maximality in all the tests

Every member is positive for every designated ideal. For any other
admissible Fσ ideal the positive members still form a maximal family
modulo that ideal.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants FSigmaRequest
open PcfProject.Ideal (finiteSet)
variable {I : Type} {J : I → SetIdeal ℕ} {A : Set (Set ℕ)}

namespace CommonPositiveFamily

theorem hit (h : CommonPositiveFamily J A) {L : SetIdeal ℕ} (ad : Admissible L)
    (fs : FSigma L) {X : Set ℕ} (pos : Positive (generatedMod L A) X) :
    ∃ a ∈ A, Positive L (X ∩ a) := by
  let t : FSigmaRequest := ⟨L,ad,fs,X⟩
  have small : #({t} : Set FSigmaRequest) < pseudoIntersectionNumber := by
    simpa using one_lt_aleph0.trans (aleph0_lt_aleph_one.trans_le pseudo_bounds.1)
  have ready : Ready J A univ {t} := by
    refine ⟨fun i => (h.modulo i).generatedMod_proper h.ordinary.1,fun r m => ?_⟩
    obtain rfl := mem_singleton_iff.mp m
    rw [inter_univ]
    exact pos
  obtain ⟨a,m,_,large⟩ := h.answer univ {t} small ready
  exact ⟨a,m,large t (mem_singleton _)⟩

theorem active_maximal (h : CommonPositiveFamily J A) {L : SetIdeal ℕ}
    (ad : Admissible L) (fs : FSigma L) :
    MaximalMod L {a ∈ A | Positive L a} := by
  have mod := adMod_active ad h.ordinary.2
  refine ⟨mod,fun X pos => ?_⟩
  by_cases big : Positive (generatedMod L A) X
  · obtain ⟨a,m,live⟩ := h.hit ad fs big
    exact ⟨a,⟨m,fun sm => live (L.subset_small sm fun _ z => z.2)⟩,live⟩
  rw [← generatedMod_active L A] at big
  have cover := mod.supportMod_covers (s := X) (of_not_not big)
  by_contra miss
  apply pos
  apply L.subset_small cover
  intro x hx
  refine ⟨hx,?_⟩
  rintro ⟨a,m,_⟩
  exact miss ⟨a,m.1,m.2⟩

theorem maximal (h : CommonPositiveFamily J A) (i : I)
    (ad : Admissible (J i)) (fs : FSigma (J i)) : MaximalMod (J i) A := by
  have eq : {a ∈ A | Positive (J i) a} = A :=
    Set.ext fun a => ⟨fun m => m.1,fun m => ⟨m,(h.modulo i).1 a m⟩⟩
  exact eq ▸ h.active_maximal ad fs

theorem mad (h : CommonPositiveFamily J A) : MAD A := by
  have ad : Admissible (finiteSet ℕ) :=
    ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩
  have eq : {a ∈ A | Positive (finiteSet ℕ) a} = A :=
    Set.ext fun a => ⟨fun m => m.1,fun m => ⟨m,h.ordinary.2.1 a m⟩⟩
  exact (mad_iff_maximalMod A).mpr ⟨h.ordinary.1,eq ▸ h.active_maximal ad
    finiteSet_presentation.fsigma⟩

theorem laflamme (h : CommonPositiveFamily J A) : Laflamme A := by
  refine laflamme_iff.mpr fun L ad fs small => ?_
  obtain ⟨a,m,_⟩ := (h.active_maximal ad fs).2 univ ad.1
  exact m.2 (small _ m.1)

theorem card (h : CommonPositiveFamily J A) (pc : pseudoIntersectionNumber = 𝔠) :
    #A = 𝔠 :=
  le_antisymm (by simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le A)
    (pc.ge.trans (MaximalMod.pseudoIntersectionNumber_le
      ((mad_iff_maximalMod _).mp h.mad).2 h.ordinary.1
      ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩
      finiteSet_presentation.fsigma))

end CommonPositiveFamily

/-- Choose the list before constructing the family. The quantifier
over other Fσ ideals is taken after construction. -/
theorem exists_common_positive_family [Nonempty I] (pc : pseudoIntersectionNumber = 𝔠)
    (size : #I < 𝔠) (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i)) :
    ∃ A, CommonPositiveFamily J A ∧ MAD A ∧ #A = 𝔠 ∧ Laflamme A ∧
      (∀ i, MaximalMod (J i) A) ∧ ∀ L : SetIdeal ℕ, Admissible L → FSigma L →
        MaximalMod L {a ∈ A | Positive L a} := by
  have sb := (size.trans_eq pc.symm).trans_le
    (tower_bounds.1.trans (tower_bounds.2.trans distributivity_le_bounding))
  obtain ⟨B,cnt,hb,live⟩ := common_fsigma_seed J sb ad fs
  obtain ⟨A,_,h⟩ := common_positive_extension pc size ad fs hb
    (cnt.le_aleph0.trans_lt aleph0_lt_continuum) live
  exact ⟨A,h,h.mad,h.card pc,h.laflamme,fun i => h.maximal i (ad i) (fs i),
    fun _ => h.active_maximal⟩

end InfinitaryCombinatorics.MADTheory
