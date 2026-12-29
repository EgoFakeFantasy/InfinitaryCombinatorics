import InfinitaryCombinatorics.Invariants.Groupwise
import InfinitaryCombinatorics.MAD.CommonFiniteBlocks
import InfinitaryCombinatorics.MAD.SimultaneousFSigmaExtension

/-!
# A common nondegenerate seed

Fewer than 𝔟 admissible Fσ ideals share one countably infinite ordinary
almost disjoint family all of whose members are positive for every
ideal on the list. When 𝔭 = 𝔠 the list may have any size below 𝔠.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants
open PcfProject.Ideal (finiteSet)
variable {I : Type} (J : I → SetIdeal ℕ)

theorem common_fsigma_seed (size : #I < boundingNumber)
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i)) :
    ∃ B : Set (Set ℕ), B.Countable ∧ R0.AlmostDisjoint B ∧ ∀ i, ADMod (J i) B := by
  obtain ⟨q,sur,fin,eq⟩ := common_fin_rb_of_fsigma J size ad fs
  have base : (finiteSet ℕ).pushforward q = finiteSet ℕ := by
    refine PcfProject.Ideal.ext fun s => ⟨?_,fun h => fin {n | s n} h⟩
    intro h
    change {n | s n}.Finite
    apply ((show (q ⁻¹' {n | s n}).Finite from h).image q).subset
    intro n hn
    obtain ⟨k,rfl⟩ := sur n
    exact ⟨k,hn,rfl⟩
  obtain ⟨D,hd,cnt⟩ := countable_seed
  have h := (adMod_fin D).mpr hd.2
  exact ⟨Set.preimage q '' D,cnt.image _,⟨hd.1.image (h.preimage_injOn base),
    (adMod_fin _).mp (h.preimage base)⟩,fun i => h.preimage (eq i)⟩

/-- Choose the list first. The resulting ordinary family still refines
positive targets for every admissible Fσ ideal outside the list too. -/
theorem simultaneous_fsigma_of_lt_continuum (pc : pseudoIntersectionNumber = 𝔠)
    (size : #I < 𝔠) (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i)) :
    ∃ (A B : Set (Set ℕ)), SimultaneousFSigma A ∧ B.Countable ∧ B.Infinite ∧ B ⊆ A ∧
      ∀ i, B ⊆ {a ∈ A | Positive (J i) a} ∧
        CompletelySeparableMod (J i) {a ∈ A | Positive (J i) a} ∧
        #{a ∈ A | Positive (J i) a} = 𝔠 := by
  have small : #I < boundingNumber := (size.trans_eq pc.symm).trans_le
    (tower_bounds.1.trans (tower_bounds.2.trans distributivity_le_bounding))
  obtain ⟨B,cnt,hb,live⟩ := common_fsigma_seed J small ad fs
  obtain ⟨A,sub,h,all⟩ := simultaneous_fsigma_on_seed pc hb
    (cnt.le_aleph0.trans_lt aleph0_lt_continuum) J ad fs
    (fun i => hb.1.mono fun a m => ⟨m,(live i).1 a m⟩)
  exact ⟨A,B,h,cnt,hb.1,sub,fun i => ⟨fun a m => ⟨sub m,(live i).1 a m⟩,all i⟩⟩

end InfinitaryCombinatorics.MADTheory
