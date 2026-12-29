import InfinitaryCombinatorics.MAD.FSigmaPseudo
import InfinitaryCombinatorics.MAD.ModuloConstruction

/-!
# Refinement modulo an Fσ ideal below 𝔭

The family of sets to avoid can be arbitrary. Positivity in the
generated ideal ensures that each finite deletion is still positive.
This gives finite intersections with the entire old family.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)} {X : Set ℕ}

theorem refine_fin_inter_of_lt_p (hf : FSigma J) (size : #A < pseudoIntersectionNumber)
    (hx : Positive (generatedMod J A) X) :
    ∃ Y ⊆ X, Positive J Y ∧ ∀ a ∈ A, (Y ∩ a).Finite := by
  let T (a : A) := a.valᶜ
  have center (s : Set A) (hs : s.Finite) : Positive J {k ∈ X | ∀ i ∈ s, k ∈ T i} := by
    intro small
    apply hx
    refine (generatedMod_small J A X).mpr
      ⟨Subtype.val '' s,hs.image _,image_subset_iff.mpr (fun i _ => i.property),?_⟩
    exact J.subset_small small fun _ h =>
      ⟨h.1,fun i hi mem => h.2 ⟨i.val,mem_image_of_mem _ hi,mem⟩⟩
  obtain ⟨Y,sub,pos,thin⟩ := hf.positive_pseudo_of_lt_p size T center
  refine ⟨Y,sub,pos,fun a ha => ?_⟩
  exact (thin ⟨a,ha⟩).subset fun _ h => ⟨h.1,fun out => out h.2⟩

theorem MaximalMod.pseudoIntersectionNumber_le (hm : MaximalMod J A) (hi : A.Infinite)
    (hj : Admissible J) (hf : FSigma J) : pseudoIntersectionNumber ≤ #A := by
  by_contra! small
  have pos : Positive (generatedMod J A) univ := hm.1.generatedMod_proper hi
  obtain ⟨Y,_,hy,thin⟩ := refine_fin_inter_of_lt_p hf small pos
  obtain ⟨a,ha,hit⟩ := hm.2 Y hy
  exact hit (hj.finite_small (thin a ha))

/-- The seed itself need only be almost disjoint modulo J. -/
theorem ADMod.extension_of_p_eq_continuum (ha : ADMod J A) (hi : A.Infinite)
    (size : #A < 𝔠) (hj : Admissible J) (hf : FSigma J)
    (pc : pseudoIntersectionNumber = 𝔠) :
    ∃ B, A ⊆ B ∧ CompletelySeparableMod J B ∧ #B = 𝔠 := by
  have step (B : Set (Set ℕ)) (_ : ADMod J B) (sm : #B < 𝔠) (Y : Set ℕ)
      (pos : Positive (generatedMod J B) Y) :
      ∃ Z ⊆ Y, Positive J Z ∧ ∀ a ∈ B, J.Small (· ∈ (Z ∩ a : Set ℕ)) := by
    obtain ⟨Z,sub,hz,thin⟩ := refine_fin_inter_of_lt_p hf (sm.trans_eq pc.symm) pos
    exact ⟨Z,sub,hz,fun a hm => hj.finite_small (thin a hm)⟩
  obtain ⟨B,sub,cs⟩ := ha.completelySeparableMod_extension hi size step
  exact ⟨B,sub,cs,cs.card hj⟩

theorem completelySeparableMod_of_p_eq_continuum (hf : FSigma J) (hj : Admissible J)
    (pc : pseudoIntersectionNumber = 𝔠) :
    ∃ A, CompletelySeparableMod J A ∧ #A = 𝔠 := by
  obtain ⟨B,hc,hi,hb⟩ := exists_countable_infinite_adMod_of_fsigma hf hj
  obtain ⟨A,_,cs⟩ := hb.extension_of_p_eq_continuum hi
    (hc.le_aleph0.trans_lt aleph0_lt_continuum) hj hf pc
  exact ⟨A,cs⟩

end InfinitaryCombinatorics.MADTheory
