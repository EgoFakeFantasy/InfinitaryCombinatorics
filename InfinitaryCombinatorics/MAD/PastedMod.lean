import InfinitaryCombinatorics.MAD.RestrictedMod

/-!
# Pasting maximal families along complementary domains

The two source ideals and the new ideal may all be different.
Only agreement on the respective pieces is required. In particular,
neither restriction is required to be proper on its own.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal
universe u
variable {X : Type u} {J K L : SetIdeal X} {A B : Set (Set X)} {U : Set X}

/-- L acts as J on U and as K off U. -/
structure Pasted (J K L : SetIdeal X) (U : Set X) : Prop where
  left : AgreeBelow J L U
  right : AgreeBelow K L Uᶜ

def pasteMod (J K : SetIdeal X) (A B : Set (Set X)) (U : Set X) : Set (Set X) :=
  restrictMod J A U ∪ restrictMod K B Uᶜ

theorem positive_parts {S : Set X} (h : Positive J S) (U : Set X) :
    Positive J (S ∩ U) ∨ Positive J (S ∩ Uᶜ) := by
  by_contra! fail
  exact h (J.subset_small (J.union_small (of_not_not fail.1) (of_not_not fail.2))
    (fun i m => (Classical.em (i ∈ U)).imp (fun u => ⟨m,u⟩) (fun u => ⟨m,u⟩)))

namespace Pasted

theorem generated (h : Pasted J K L U) (A B : Set (Set X)) :
    Pasted (generatedMod J A) (generatedMod K B) (generatedMod L (pasteMod J K A B U)) U := by
  constructor
  · exact h.left.generated (fun _ m => restrictMod_subset m)
  · rw [pasteMod,union_comm]
    exact h.right.generated (fun _ m => (restrictMod_subset m).trans (by rw [compl_compl]))

theorem ad (h : Pasted J K L U) (ha : ADMod J A) (hb : ADMod K B) :
    ADMod L (pasteMod J K A B U) := by
  have l := h.left.restrict_ad ha
  have r := h.right.restrict_ad hb
  refine ⟨fun a m => m.elim (l.1 a) (r.1 a),?_⟩
  rintro a (ma|ma) b (mb|mb) ne
  · exact l.2 _ ma _ mb ne
  · exact L.subset_small L.empty_small fun _ m =>
      (restrictMod_subset mb m.2 (restrictMod_subset ma m.1)).elim
  · exact L.subset_small L.empty_small fun _ m =>
      (restrictMod_subset ma m.1 (restrictMod_subset mb m.2)).elim
  exact r.2 _ ma _ mb ne

theorem maximal (h : Pasted J K L U) (ha : MaximalMod J A) (hb : MaximalMod K B) :
    MaximalMod L (pasteMod J K A B U) := by
  refine ⟨h.ad ha.1 hb.1,fun S pos => ?_⟩
  rcases positive_parts pos U with l|r
  · obtain ⟨a,ma,hit⟩ := h.left.restrict_hit ha l
    exact ⟨a,Or.inl ma,hit⟩
  obtain ⟨b,mb,hit⟩ := h.right.restrict_hit hb r
  exact ⟨b,Or.inr mb,hit⟩

/-- Compare the pasted ideal with its two sources under a nesting
hypothesis. This applies to the generated ideals as well. -/
theorem between (h : Pasted J K L U) (inc : PcfProject.Ideal.Le J K) :
    PcfProject.Ideal.Le J L ∧ PcfProject.Ideal.Le L K := by
  constructor
  · intro S small
    have x := (h.left ({i | S i} ∩ U) inter_subset_right).mp
      (J.subset_small small fun _ m => m.1)
    have y := (h.right ({i | S i} ∩ Uᶜ) inter_subset_right).mp
      (K.subset_small (inc _ small) fun _ m => m.1)
    exact L.subset_small (L.union_small x y) fun i m =>
      (Classical.em (i ∈ U)).imp (fun u => ⟨m,u⟩) (fun u => ⟨m,u⟩)
  intro S small
  have x := (h.left ({i | S i} ∩ U) inter_subset_right).mpr
    (L.subset_small small fun _ m => m.1)
  have y := (h.right ({i | S i} ∩ Uᶜ) inter_subset_right).mpr
    (L.subset_small small fun _ m => m.1)
  exact K.subset_small (K.union_small (inc _ x) y) fun i m =>
    (Classical.em (i ∈ U)).imp (fun u => ⟨m,u⟩) (fun u => ⟨m,u⟩)

end Pasted
end InfinitaryCombinatorics.MADTheory
