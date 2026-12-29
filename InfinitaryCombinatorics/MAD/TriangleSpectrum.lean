import InfinitaryCombinatorics.MAD.TriangleCopy
import InfinitaryCombinatorics.MAD.BlockPresentation

/-!
# A strict Katětov upper bound for positive restrictions

The forward comparison can use a bijection. Even unrestricted
Katětov reduction in the reverse direction fails by P⁺.
-/

namespace InfinitaryCombinatorics
open Set SetIdeal Cardinal

variable {J : SetIdeal ℕ} {Y : Set ℕ} {A : Set (Set ℕ)}

theorem SetIdeal.PositivePseudointersections.localize
    (h : PositivePseudointersections J) (hj : Admissible J) (Y : Set ℕ) :
    PositivePseudointersections (J.localize (· ∈ Y)) := by
  intro D down pos
  obtain ⟨Z,large,sub⟩ := h (fun n => D n ∩ Y)
    (fun _ _ le => inter_subset_inter (down le) Subset.rfl) pos
  refine ⟨Z ∩ Y,?_,fun n => (sub n).subset fun _ m =>
    ⟨m.1.1,fun h => m.2 h.1⟩⟩
  intro small
  apply large
  apply J.subset_small (J.union_small (hj.finite_small (sub 0)) small)
  intro x hx
  by_cases m : x ∈ Y
  · exact Or.inr ⟨⟨hx,m⟩,m⟩
  exact Or.inl ⟨hx,fun h => m h.2⟩

namespace MADTheory

theorem no_triangle_reduction (ha : ADFamily A) (hj : Admissible J)
    (pp : PositivePseudointersections J) (pos : Positive (generatedMod J A) Y) :
    ¬ Katetov Triangular.W ((generatedMod J A).localize (· ∈ Y)) := by
  have adm := generatedMod_admissible hj
    (show (generatedMod J A).IsProper from fun all =>
      pos ((generatedMod J A).subset_small all fun _ _ => trivial))
  have plus := (adMod_active hj ha).generatedMod_pPlus hj pp
  rw [generatedMod_active] at plus
  have loc : Admissible ((generatedMod J A).localize (· ∈ Y)) :=
    ⟨((generatedMod J A).localize_isProper_iff _).mpr pos,fun i =>
      (generatedMod J A).subset_small (adm.2 i) fun _ m => m.1⟩
  rintro ⟨f,hf⟩
  exact Triangular.not_katetovMap_W loc (plus.localize adm Y) f hf

theorem strict_triangle_width {C : ℕ → Set ℕ} (ha : ADFamily A)
    (size : #A < almostDisjointnessNumber) (split : #A < R0.splittingNumber)
    (hc : ∀ n, (C n).Finite) (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (pos : Positive (generatedMod (blockWidth C) A) Y) :
    let L := (generatedMod (blockWidth C) A).localize (· ∈ Y)
    CopyBelow L Triangular.W ∧ ¬ Katetov Triangular.W L := by
  intro L
  have proper : (blockWidth C).IsProper := fun all => pos
    (le_generatedMod _ _ _ ((blockWidth C).subset_small all fun _ _ => trivial))
  refine ⟨?_,no_triangle_reduction ha (blockWidth_admissible proper)
    (blockWidth_fsigma hc).positivePseudointersections pos⟩
  obtain ⟨r,u,_,lands,mono,pull⟩ := BlockRows.triangle_reduction ha size split hc dis pos
  apply Triangular.copyBelow_of_on mono
  intro s hs
  apply Triangular.small_of_on (pull (s ∩ Y) hs)
  rintro t ⟨ht,supp⟩
  obtain ⟨k,i,le,rfl⟩ := mem_iUnion.mp supp
  exact ⟨ht,(lands k i le).1⟩

theorem strict_triangle_fin (ha : ADFamily A)
    (size : #A < almostDisjointnessNumber) (pos : ¬ InIdeal A Y) :
    let L := (generatedIdeal A).localize (· ∈ Y)
    CopyBelow L Triangular.W ∧ ¬ Katetov Triangular.W L := by
  intro L
  refine ⟨Triangular.ordinary_copy ha size pos,?_⟩
  have hj : Admissible (PcfProject.Ideal.finiteSet ℕ) :=
    ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩
  unfold L
  rw [← generatedMod_fin]
  exact no_triangle_reduction ha hj finiteSet_presentation.fsigma.positivePseudointersections
    (by rw [generatedMod_fin]; exact pos)

end MADTheory
end InfinitaryCombinatorics
