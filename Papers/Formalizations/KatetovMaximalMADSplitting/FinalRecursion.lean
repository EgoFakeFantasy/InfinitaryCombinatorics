import Formalizations.KatetovMaximalMADSplitting.FinalRecursionSchedule
namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal
noncomputable section
variable {E : SIndex → Set ℕ} {addOk : Stage E → Stage E → Prop}
variable (S : StepInterface E addOk) (B : RecursionBudget E addOk)
abbrev F := (finalStage S B).family

theorem final_seed (n : ℕ) : initialSeed n ∈ (finalStage S B).seeds :=
  (finalStage_extends_initial S B).choose_spec.1 (initialSeed_mem_stage E n)

theorem final_identity_seed (n : ℕ) : ReducedImage (finalStage S B).M 1 1 (initialSeed n) ∈ F S B :=
  seed_identity_in_family (finalStage S B).M (final_seed S B n) (initialSeed_infinite n)

theorem final_ad : ADFamily (F S B) := reducedFamily_ad (finalStage S B).M (finalStage S B).seedInd

theorem final_identity_injective :
    Function.Injective (fun n => ReducedImage (finalStage S B).M 1 1 (initialSeed n)) := by
  intro n m h
  by_contra hn
  have hE := SetEqFin.inter (identityReducedImage_equiv (finalStage S B).M (initialSeed n))
    (identityReducedImage_equiv (finalStage S B).M (initialSeed m))
  have hfin : (initialSeed n ∩ initialSeed m).Finite := by rw [(initialSeed_disjoint hn).inter_eq]; exact finite_empty
  apply hfin.not_infinite
  apply hE.infinite_iff.mp
  change ReducedImage (finalStage S B).M 1 1 (initialSeed n) = ReducedImage (finalStage S B).M 1 1 (initialSeed m) at h
  rw [← h,inter_self]
  exact (final_ad S B).1 _ (final_identity_seed S B n)

theorem final_infinite_ad : R0.AlmostDisjoint (F S B) := by
  refine ⟨?_,final_ad S B⟩
  exact (infinite_range_of_injective (final_identity_injective S B)).mono
    (range_subset_iff.mpr (final_identity_seed S B))

theorem final_weaklyTight : WeaklyTight (F S B) := by
  refine ⟨final_infinite_ad S B,?_⟩
  intro X hX
  obtain ⟨_,A,hA,hhit⟩ := final_rowStep S B X hX
  let i := schedule.symm (Sum.inr X)
  have hs : A ∈ (finalStage S B).seeds := (finalStage_extends_after S B i).choose_spec.1 hA
  have hI : A.Infinite := (finalStage S B).seedInfinite _ hs
  let C := ReducedImage (finalStage S B).M 1 1 A
  have hc : C ∈ F S B := seed_identity_in_family (finalStage S B).M hs hI
  refine ⟨C,inIdeal_of_mem hc,hhit.mono ?_⟩
  intro n hn
  exact (SetEqFin.inter ⟨AlmostSubset.refl _,AlmostSubset.refl _⟩
    (identityReducedImage_equiv (finalStage S B).M A)).infinite_iff.mpr hn

theorem final_uniform : KatetovUniform (F S B) := by
  classical
  apply katetovUniform_iff.mpr
  refine ⟨(final_weaklyTight S B).mad,?_⟩
  intro X hX
  obtain ⟨_,g,hg,_,hsub⟩ := final_setStep S B X hX
  let i := schedule.symm (Sum.inl X)
  let r : (finalStage S B).P := ⟨g,(finalStage_extends_after S B i).choose hg⟩
  have hXinf : X.Infinite := fun h => hX (inIdeal_of_finite _ h)
  obtain ⟨x,hx⟩ := hXinf.nonempty
  let f : ℕ → ℕ := fun n => if (finalStage S B).M.repr r n ∈ X then (finalStage S B).M.repr r n else x
  have hsub' : AlmostSubset (range ((finalStage S B).M.repr r)) X := by simpa [r,(finalStage S B).compatible] using hsub
  have ht : TailEq f ((finalStage S B).M.repr r) := by
    apply ((hsub').preimage ((finalStage S B).M.injective r).injOn).subset
    intro n hn
    have hn' : (finalStage S B).M.repr r n ∉ X := by
      intro hh
      exact hn (by simp [f,hh])
    exact ⟨mem_range_self _,hn'⟩
  refine ⟨f,range_subset_iff.mpr ?_,?_⟩
  · intro n
    by_cases h : (finalStage S B).M.repr r n ∈ X
    · simp [f,h]
    · simp [f,h,hx]
  · intro A hA
    exact ideal_almost_mono (reducedFamily_preimage (finalStage S B).M (finalStage S B).seeds r hA) (ht.preimage A).1

end
end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
