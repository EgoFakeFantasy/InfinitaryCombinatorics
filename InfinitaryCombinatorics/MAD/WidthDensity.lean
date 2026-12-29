import InfinitaryCombinatorics.MAD.TraceObstruction
import InfinitaryCombinatorics.MAD.ChainWidthMaximum
import InfinitaryCombinatorics.MAD.TriangularLoss

/-!
# Density of the component sets

Inside any infinite domain we can place disjoint finite blocks of
unbounded size. If all component sets meet the domain only finitely,
the resulting width ideal witnesses an obstruction with no active
components.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

theorem component_density {ι : Type} {K : ι → SetIdeal ℕ} {θ : Cardinal.{0}}
    (none : ∀ C : ℕ → Set ℕ, (∀ n, (C n).Finite) →
      Pairwise (fun i j => Disjoint (C i) (C j)) →
      ∀ T : Set ℕ, ¬ TraceObstruction K (blockWidth C) T θ)
    {D : Set ℕ} (inf : D.Infinite) :
    ∃ E ⊆ D, E.Infinite ∧ E ∈ componentSets K := by
  let f (n : ℕ) := (inf.natEmbedding D n).val
  have inj : Function.Injective f := Subtype.val_injective.comp (inf.natEmbedding D).injective
  let C (n : ℕ) := f '' Triangular.C n
  have inside (n) : C n ⊆ D := by
    rintro _ ⟨i,_,rfl⟩
    exact (inf.natEmbedding D i).property
  let J := blockWidth C
  have pos : Positive J D := by
    rintro ⟨r,bound⟩
    obtain ⟨n,large⟩ := blockWidth_proper_iff.mp Triangular.proper r
    apply large.not_ge
    rw [← inj.encard_image]
    exact (encard_le_encard (subset_inter (inside n) Subset.rfl)).trans (bound n)
  have hj : Admissible J := blockWidth_admissible
    (fun h => pos (J.subset_small h fun _ _ => trivial))
  by_contra fail
  have small (s) (hs : s ∈ componentSets K) : J.Small (· ∈ (s ∩ D : Set ℕ)) := by
    obtain ⟨i,h⟩ := hs
    exact hj.finite_small (not_infinite.mp fun hi =>
      fail ⟨s ∩ D,inter_subset_right,hi,i,(K i).subset_small h fun _ m => m.1⟩)
  have empty : activeTraces K J D = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro i ⟨s,hs,hit⟩
    exact hit (small s ⟨i,hs⟩)
  have le : PcfProject.Ideal.Le (generatedMod J (componentSets K)) (J.localize (· ∈ D)) :=
    generatedMod_le_iff.mpr ⟨fun _ hs => J.subset_small hs fun _ m => m.1,small⟩
  apply none C (fun n => (Triangular.finite n).image f)
    (fun _ _ ne => disjoint_image_of_injective inj (Triangular.disjoint ne)) D
  change TraceObstruction K J D θ
  rw [TraceObstruction,empty]
  exact ⟨fun h => pos (J.subset_small (le _ h) fun _ m => ⟨m,m⟩),by simp,by simp⟩

end InfinitaryCombinatorics.MADTheory
