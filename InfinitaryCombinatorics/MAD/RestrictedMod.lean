import InfinitaryCombinatorics.MAD.LocalizedPIdeal

/-!
# Positive traces on one piece of a partition

Keep the actual intersections. Agreement of the base ideals on one
piece transfers positivity, disjointness and the entire generated ideal
there. The opposite piece can carry any additional generators.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal
universe u
variable {X : Type u} {J K L : SetIdeal X} {A B : Set (Set X)} {U : Set X}

def AgreeBelow (J L : SetIdeal X) (U : Set X) : Prop :=
  ∀ S ⊆ U, J.Small (· ∈ S) ↔ L.Small (· ∈ S)

def restrictMod (J : SetIdeal X) (A : Set (Set X)) (U : Set X) : Set (Set X) :=
  {S | Positive J S ∧ ∃ a ∈ A, S = a ∩ U}

theorem restrictMod_subset {S : Set X} (m : S ∈ restrictMod J A U) : S ⊆ U := by
  obtain ⟨_,a,_,rfl⟩ := m
  exact inter_subset_right

namespace AgreeBelow

theorem positive (agree : AgreeBelow J L U) {S : Set X} (sub : S ⊆ U) :
    Positive J S ↔ Positive L S := not_congr (agree _ sub)

theorem restrict_ad (agree : AgreeBelow J L U) (ha : ADMod J A) :
    ADMod L (restrictMod J A U) := by
  refine ⟨fun _ m => (agree.positive (restrictMod_subset m)).mp m.1,?_⟩
  rintro _ ⟨_,a,ma,rfl⟩ _ ⟨_,b,mb,rfl⟩ diff
  apply (agree _ (inter_subset_left.trans inter_subset_right)).mp
  exact J.subset_small (ha.2 _ ma _ mb (fun eq => diff (by rw [eq])))
    fun _ h => ⟨h.1.1,h.2.1⟩

theorem restrict_hit (agree : AgreeBelow J L U) (ha : MaximalMod J A)
    {S : Set X} (pos : Positive L (S ∩ U)) :
    ∃ a ∈ restrictMod J A U, Positive L (S ∩ a) := by
  obtain ⟨a,ma,hit⟩ := ha.2 _ ((agree.positive inter_subset_right).mpr pos)
  rw [inter_assoc,inter_comm U] at hit
  exact ⟨a ∩ U,⟨fun h => hit (J.subset_small h fun _ m => m.2),a,ma,rfl⟩,
    (agree.positive (inter_subset_right.trans inter_subset_right)).mp hit⟩

theorem generated (agree : AgreeBelow J L U) (other : ∀ b ∈ B, b ⊆ Uᶜ) :
    AgreeBelow (generatedMod J A) (generatedMod L (restrictMod J A U ∪ B)) U := by
  let M := generatedMod L (restrictMod J A U ∪ B)
  let N := generatedMod J A
  have into : PcfProject.Ideal.Le N (M.localize (· ∈ U)) := by
    refine generatedMod_le_iff.mpr ⟨fun S sm => ?_,fun a ma => ?_⟩
    · exact le_generatedMod L _ _ ((agree ({i | S i} ∩ U) inter_subset_right).mp
        (J.subset_small sm fun _ m => m.1))
    by_cases small : J.Small (· ∈ (a ∩ U : Set X))
    · exact le_generatedMod L _ _ ((agree _ inter_subset_right).mp small)
    exact generatedMod_mem L (A := restrictMod J A U ∪ B) (a := a ∩ U)
      (Or.inl ⟨small,a,ma,rfl⟩)
  have back : PcfProject.Ideal.Le M (N.localize (· ∈ U)) := by
    refine generatedMod_le_iff.mpr ⟨fun S sm => ?_,?_⟩
    · exact le_generatedMod J _ _ ((agree ({i | S i} ∩ U) inter_subset_right).mpr
        (L.subset_small sm fun _ m => m.1))
    rintro b (⟨_,a,ma,rfl⟩|m)
    · exact N.subset_small (generatedMod_mem J ma) fun _ h => h.1.1
    exact N.subset_small N.empty_small fun _ h => (other b m h.1 h.2).elim
  intro S sub
  exact ⟨fun h => M.subset_small (into _ h) fun _ m => ⟨m,sub m⟩,
    fun h => N.subset_small (back _ h) fun _ m => ⟨m,sub m⟩⟩

end AgreeBelow
end InfinitaryCombinatorics.MADTheory
