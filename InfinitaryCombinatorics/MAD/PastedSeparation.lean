import InfinitaryCombinatorics.MAD.PastedMod
import InfinitaryCombinatorics.MAD.ModuloRecursion
import InfinitaryCombinatorics.MAD.ModuloSupportOrder

/-!
# Ordering pasted extensions and retaining complete separability

When the first ideal is below the second, enlarging the second piece
modulo the first ideal enlarges the pasted ideal. In the maximal case,
properness of the generated ideal guarantees an infinite pasted family.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal
universe u

theorem Pasted.le {X : Type u} {J K L M : SetIdeal X} {U V : Set X}
    (h : Pasted J K L U) (h' : Pasted J K M V)
    (inc : PcfProject.Ideal.Le J K) (exception : J.Small (· ∈ (V \ U : Set X))) :
    PcfProject.Ideal.Le L M := by
  intro S small
  have lo := (h.left ({i | S i} ∩ U) inter_subset_right).mpr
    (L.subset_small small fun _ m => m.1)
  have left := (h'.left ({i | S i} ∩ V) inter_subset_right).mp (J.subset_small
    (J.union_small lo exception) fun i m =>
      (Classical.em (i ∈ U)).imp (fun u => ⟨m.1,u⟩) (fun u => ⟨m.2,u⟩))
  have right := (h'.right ({i | S i} ∩ Vᶜ) inter_subset_right).mp
    (K.subset_small ((h.between inc).2 _ small) fun _ m => m.1)
  exact M.subset_small (M.union_small left right) fun i m =>
    (Classical.em (i ∈ V)).imp (fun v => ⟨m,v⟩) (fun v => ⟨m,v⟩)

theorem MaximalMod.infinite_of_proper {X : Type u} {J : SetIdeal X} {A : Set (Set X)}
    (hm : MaximalMod J A) (ok : (generatedMod J A).IsProper) : A.Infinite :=
  fun fin => ok ((hm.generatedMod_small_iff univ).mpr (fin.subset (sep_subset _ _)))

theorem Pasted.complete {J K L : SetIdeal ℕ} {A B : Set (Set ℕ)} {U : Set ℕ}
    (h : Pasted J K L U) (ha : CompletelySeparableMod J A)
    (hb : CompletelySeparableMod K B) (ok : (generatedMod L (pasteMod J K A B U)).IsProper) :
    CompletelySeparableMod L (pasteMod J K A B U) := by
  have hm := h.maximal ha.2.1 hb.2.1
  refine ⟨hm.infinite_of_proper ok,hm,fun S pos => ?_⟩
  rcases positive_parts pos U with l|r
  · obtain ⟨a,ma,sub⟩ :=
      ha.2.2 _ (((h.generated A B).left.positive inter_subset_right).mpr l)
    exact ⟨a,Or.inl ⟨ha.2.1.1.1 _ ma,a,ma,(inter_eq_self_of_subset_left
      (sub.trans inter_subset_right)).symm⟩,sub.trans inter_subset_left⟩
  obtain ⟨b,mb,sub⟩ :=
    hb.2.2 _ (((h.generated A B).right.positive inter_subset_right).mpr r)
  exact ⟨b,Or.inr ⟨hb.2.1.1.1 _ mb,b,mb,(inter_eq_self_of_subset_left
    (sub.trans inter_subset_right)).symm⟩,sub.trans inter_subset_left⟩

/-- If the source families have finite intersections, the same holds
after changing the positivity test and keeping the selected traces. -/
theorem pasteMod_ordinary {J K : SetIdeal ℕ} {A B : Set (Set ℕ)}
    (hj : Admissible J) (hk : Admissible K) (a : ADFamily A) (b : ADFamily B)
    (U : Set ℕ) : ADFamily (pasteMod J K A B U) := by
  let F := PcfProject.Ideal.finiteSet ℕ
  have h : Pasted F F F U := ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  apply ((adMod_fin _).mp (h.ad ((adMod_fin _).mpr a) ((adMod_fin _).mpr b))).mono
  rintro _ (left|right)
  · exact Or.inl ⟨fun sm => left.1 (hj.finite_small sm),left.2⟩
  exact Or.inr ⟨fun sm => right.1 (hk.finite_small sm),right.2⟩

end InfinitaryCombinatorics.MADTheory
