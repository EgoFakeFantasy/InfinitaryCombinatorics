import Formalizations.KatetovMaximalMADSplitting.FinalRecursion
namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal
noncomputable section
variable {E : SIndex → Set ℕ} {addOk : Stage E → Stage E → Prop}
variable (S : StepInterface E addOk) (B : RecursionBudget E addOk)
abbrev Pos := {X : Set ℕ // ¬InIdeal (F S B) X}

def chosenMap (X : Pos S B) : MapClass :=
  Classical.choose (final_setStep S B X.val X.property).2

theorem chosenMap_spec (X : Pos S B) :
    chosenMap S B X ∈ (run S B (schedule.symm (Sum.inl X.val))).2.P ∧
    chosenMap S B X ∉ (run S B (schedule.symm (Sum.inl X.val))).1.P ∧
    AlmostSubset (range (chosenMap S B X).repr) X.val :=
  Classical.choose_spec (final_setStep S B X.val X.property).2

def chosenNum (X : Pos S B) : (finalStage S B).P :=
  ⟨chosenMap S B X,(finalStage_extends_after S B (schedule.symm (Sum.inl X.val))).choose
    (chosenMap_spec S B X).1⟩

theorem chosenNum_injective : Function.Injective (chosenNum S B) := by
  intro X Y he
  by_contra hn
  let i := schedule.symm (Sum.inl X.val)
  let j := schedule.symm (Sum.inl Y.val)
  have hij : i ≠ j := fun h => hn (Subtype.ext (Sum.inl.inj (schedule.symm.injective h)))
  have he' : chosenMap S B X = chosenMap S B Y := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hij with h|h
  · have hh := (run_spec S B j).2.2.1 ⟨i,h⟩
    apply (chosenMap_spec S B Y).2.1
    rw [← he']
    exact hh.1.choose (chosenMap_spec S B X).1
  · have hh := (run_spec S B i).2.2.1 ⟨j,h⟩
    apply (chosenMap_spec S B X).2.1
    rw [he']
    exact hh.1.choose (chosenMap_spec S B Y).1

def chosenActor (X : Pos S B) : Set ℕ :=
  ReducedImage (finalStage S B).M (chosenNum S B X) 1 (initialSeed 0)

theorem chosenActor_mem (X : Pos S B) : chosenActor S B X ∈ F S B := by
  let M := (finalStage S B).M
  have hi : (M.repr 1 ⁻¹' initialSeed 0).Infinite := by
    have h := (identityReducedImage_equiv M (initialSeed 0)).infinite_iff.mpr (initialSeed_infinite 0)
    exact fun hf => h (hf.image _)
  exact ⟨hi.image (M.injective _).injOn,chosenNum S B X,1,initialSeed 0,final_seed S B 0,
    M.identity_reduced _,rfl⟩

theorem chosenActor_subset (X : Pos S B) : AlmostSubset (chosenActor S B X) X.val := by
  apply (almostSubset_of_subset (show chosenActor S B X ⊆ range ((finalStage S B).M.repr (chosenNum S B X)) from
    by rintro _ ⟨n,_,rfl⟩; exact mem_range_self _)).trans
  simpa [(finalStage S B).compatible,chosenNum] using (chosenMap_spec S B X).2.2

theorem chosenActor_injective : Function.Injective (chosenActor S B) := by
  intro X Y h
  let M := (finalStage S B).M
  have hi : (chosenActor S B X ∩ chosenActor S B Y).Infinite := by
    rw [← h,inter_self]
    exact (final_ad S B).1 _ (chosenActor_mem S B X)
  have hR : (range (M.repr (chosenNum S B X)) ∩ range (M.repr (chosenNum S B Y))).Infinite :=
    hi.mono (by rintro _ ⟨⟨a,_,rfl⟩,⟨b,_,hb⟩⟩; exact ⟨mem_range_self _,⟨b,hb⟩⟩)
  apply chosenNum_injective S B
  rcases M.compare (chosenNum S B X) (chosenNum S B Y) hR with hxy|hyx
  · obtain ⟨t,ht⟩ := hxy
    exact (reduced_overlap_factor M (finalStage S B).seedInd (final_seed S B 0)
      (final_seed S B 0) (M.identity_reduced _) ht (by simpa only [chosenActor,inter_comm] using hi)).1.symm
  · obtain ⟨t,ht⟩ := hyx
    exact (reduced_overlap_factor M (finalStage S B).seedInd (final_seed S B 0)
      (final_seed S B 0) (M.identity_reduced _) ht (by simpa only [chosenActor] using hi)).1

/-- Assign a distinct trimmed representative to each finally positive job. -/
def trimmedRep (a : F S B) : Set ℕ := by
  classical
  exact if h : ∃ X : Pos S B, chosenActor S B X = a.val then
    a.val ∩ (Classical.choose h).val else a.val

theorem trimmedRep_eqFin (a : F S B) : SetEqFin (trimmedRep S B a) a.val := by
  classical
  unfold trimmedRep
  split
  · rename_i h
    refine ⟨almostSubset_of_subset inter_subset_left,?_⟩
    have hc := chosenActor_subset S B (Classical.choose h)
    rw [Classical.choose_spec h] at hc
    exact hc.subset (by intro x hx; exact ⟨hx.1,fun hX => hx.2 ⟨hx.1,hX⟩⟩)
  · exact ⟨AlmostSubset.refl _,AlmostSubset.refl _⟩

def trimmedFamily : Set (Set ℕ) := range (trimmedRep S B)

theorem trimmedRep_injective : Function.Injective (trimmedRep S B) := by
  intro a b he
  apply Subtype.ext
  by_contra hn
  have hf := (final_ad S B).2 a.val a.property b.val b.property hn
  have hi := (trimmedRep_eqFin S B a).infinite_iff.mpr ((final_ad S B).1 _ a.property)
  have hc := (SetEqFin.inter (trimmedRep_eqFin S B a) (trimmedRep_eqFin S B b)).infinite_iff
  apply hf.not_infinite (hc.mp ?_)
  rw [← he,inter_self]
  exact hi

theorem trimmed_ad : R0.AlmostDisjoint (trimmedFamily S B) := by
  refine ⟨?_,?_,?_⟩
  · letI : Infinite (F S B) := (final_infinite_ad S B).1.to_subtype
    exact infinite_range_of_injective (trimmedRep_injective S B)
  · rintro a ⟨b,rfl⟩
    exact (trimmedRep_eqFin S B b).infinite_iff.mpr ((final_ad S B).1 _ b.property)
  · rintro a ⟨a,rfl⟩ b ⟨b,rfl⟩ h
    exact not_infinite.mp (fun hi => ((final_ad S B).2 _ a.property _ b.property
      (fun he => h (congrArg (trimmedRep S B) (Subtype.ext he)))).not_infinite
        ((SetEqFin.inter (trimmedRep_eqFin S B a) (trimmedRep_eqFin S B b)).infinite_iff.mp hi))

theorem ideal_of_generators {A D : Set (Set ℕ)} (h : ∀ a ∈ A, InIdeal D a)
    {X : Set ℕ} (hX : InIdeal A X) : InIdeal D X := by
  obtain ⟨V,hV,hVA,hsub⟩ := hX
  apply ideal_almost_mono _ hsub
  have hfin : ∀ W : Set (Set ℕ), W.Finite → W ⊆ A → InIdeal D (⋃ a ∈ W,a) := by
    intro W hW
    induction W,hW using Set.Finite.induction_on with
    | empty => intro _; simpa using inIdeal_of_finite D (finite_empty : (∅ : Set ℕ).Finite)
    | @insert a W ha hW ih =>
      intro hWA
      rw [biUnion_insert]
      exact (h a (hWA (mem_insert a W))).union (ih (fun b hb => hWA (mem_insert_of_mem _ hb)))
  exact hfin V hV hVA

theorem trimmed_ideal (X : Set ℕ) :
    InIdeal (trimmedFamily S B) X ↔ InIdeal (F S B) X := by
  constructor
  · apply ideal_of_generators
    rintro _ ⟨a,rfl⟩
    exact ideal_almost_mono (inIdeal_of_mem a.property) (trimmedRep_eqFin S B a).1
  · apply ideal_of_generators
    intro a ha
    exact ideal_almost_mono (inIdeal_of_mem (mem_range_self (⟨a,ha⟩ : F S B)))
      (trimmedRep_eqFin S B ⟨a,ha⟩).2

theorem trimmed_cs : CompletelySeparable (trimmedFamily S B) := by
  classical
  refine ⟨trimmed_ad S B,?_⟩
  intro X hX
  let x : Pos S B := ⟨X,fun h => hX ((trimmed_ideal S B X).mpr h)⟩
  let a : F S B := ⟨chosenActor S B x,chosenActor_mem S B x⟩
  refine ⟨trimmedRep S B a,mem_range_self _,?_⟩
  unfold trimmedRep
  split
  · rename_i h
    have he : Classical.choose h = x := chosenActor_injective S B (Classical.choose_spec h)
    rw [he]
    exact inter_subset_right
  · rename_i h
    exact False.elim (h ⟨x,rfl⟩)

theorem trimmed_weaklyTight : WeaklyTight (trimmedFamily S B) := by
  refine ⟨trimmed_ad S B,?_⟩
  intro X hX
  obtain ⟨a,ha,hi⟩ := (final_weaklyTight S B).2 X
    (fun n h => hX n ((trimmed_ideal S B _).mpr h))
  exact ⟨a,(trimmed_ideal S B _).mpr ha,hi⟩

theorem trimmed_uniform : KatetovUniform (trimmedFamily S B) := by
  apply katetovUniform_iff.mpr
  refine ⟨(trimmed_cs S B).mad,?_⟩
  intro X hX
  obtain ⟨f,hf,hm⟩ := (katetovUniform_iff.mp (final_uniform S B)).2 X
    (fun h => hX ((trimmed_ideal S B _).mpr h))
  exact ⟨f,hf,fun a ha => (trimmed_ideal S B _).mpr (hm a ((trimmed_ideal S B _).mp ha))⟩

theorem trimmed_maximal : KatetovMaximal (trimmedFamily S B) :=
  (trimmed_weaklyTight S B).maximal_of_uniform (trimmed_uniform S B)

end
end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
