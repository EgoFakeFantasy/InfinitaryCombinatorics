import InfinitaryCombinatorics.MAD.MarkedSelector

/-!
# Splitting on a prescribed infinite set of block indices

Pull back along an injection into the given set. Once a centered
uncountable subfamily of the pullback has been found, all its original
traces form a centered uncountable family as well.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set TopologicalSpace

variable {I : Set ℕ} {T A : Set (Set ℕ)} {C : FinSequence ℕ}

theorem uncountable_centered_of_relative_splitting (inf : I.Infinite)
    (split : ∀ Z ⊆ I, Z.Infinite → ∃ t ∈ T, R0.Splits t Z) :
    ∃ S ⊆ T, R0.Centered S ∧ ¬ S.Countable := by
  let e := inf.natEmbedding I
  let f (n : ℕ) := (e n).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  let pull (t : Set ℕ) := f ⁻¹' t
  have lifted : R0.Splitting (pull '' T) := by
    intro Z hz
    have sub : f '' Z ⊆ I := image_subset_iff.mpr fun n _ => (e n).property
    obtain ⟨t,mem,yes,no⟩ := split _ sub (hz.image inj.injOn)
    refine ⟨pull t,mem_image_of_mem _ mem,?_,?_⟩
    · intro fin
      apply yes
      apply (fin.image f).subset
      rintro _ ⟨⟨i,mi,rfl⟩,mt⟩
      exact ⟨i,⟨mi,mt⟩,rfl⟩
    intro fin
    apply no
    apply (fin.image f).subset
    rintro _ ⟨⟨i,mi,rfl⟩,mt⟩
    exact ⟨i,⟨mi,mt⟩,rfl⟩
  obtain ⟨P,sub,cen,many⟩ := uncountable_centered_of_splitting lifted
  let S := {t ∈ T | pull t ∈ P}
  refine ⟨S,fun _ m => m.1,?_,?_⟩
  · intro F hs fin ne
    have incl : pull '' F ⊆ P := image_subset_iff.mpr fun _ h => (hs h).2
    have large := cen _ incl (fin.image pull) (ne.image pull)
    apply (large.image inj.injOn).mono
    rintro _ ⟨i,hi,rfl⟩
    exact mem_iInter₂.mpr fun t mt => mem_iInter₂.mp hi _ (mem_image_of_mem pull mt)
  intro count
  apply many
  apply (count.image pull).mono
  intro s h
  obtain ⟨t,mt,eq⟩ := sub h
  exact ⟨t,⟨mt,eq.symm ▸ h⟩,eq⟩

theorem centered_traces_of_relative_splitting (inf : I.Infinite)
    (split : ∀ Z ⊆ I, Z.Infinite → ∃ b ∈ A, R0.Splits (R0.trace C b) Z) :
    ∃ S, R0.Centered S ∧ ¬ S.Countable ∧
      ∀ s ∈ S, ∃ b ∈ A, s = I ∩ R0.trace C b := by
  let T := (fun b => I ∩ R0.trace C b) '' A
  have localSplit : ∀ Z ⊆ I, Z.Infinite → ∃ t ∈ T, R0.Splits t Z := by
    intro Z sub hz
    obtain ⟨b,mb,yes,no⟩ := split _ sub hz
    refine ⟨I ∩ R0.trace C b,mem_image_of_mem (fun b => I ∩ R0.trace C b) mb,?_,?_⟩
    · apply yes.mono
      exact fun _ h => ⟨h.1,sub h.1,h.2⟩
    apply no.mono
    exact fun _ h => ⟨h.1,fun m => h.2 m.2⟩
  obtain ⟨S,sub,cen,many⟩ := uncountable_centered_of_relative_splitting inf localSplit
  refine ⟨S,cen,many,?_⟩
  intro s h
  obtain ⟨b,mb,eq⟩ := sub h
  exact ⟨b,mb,eq.symm⟩

end InfinitaryCombinatorics.MADTheory
