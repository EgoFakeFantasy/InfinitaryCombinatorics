import Formalizations.CHBracket.Expansion

/-!
# Jointly closed source and target samples

The critical ordinal and an arbitrary parameter are in the source.
The diagonal representative is present even for a non-normal measure.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection
variable {κ : Cardinal.{0}} {m : MeasureAt κ} {n : ℕ}

structure Samples (m : MeasureAt κ) where
  src : Set (Node κ)
  tgt : Set (Stream κ)
  smallSrc : Fits κ src
  smallTgt : Fits κ tgt
  base : topNode m.unc.le ∈ src
  diagonal : ordNode m.unc.le ∈ tgt
  constantStreams : ∀ x ∈ src, (fun _ => x) ∈ tgt
  traces : ∀ f ∈ tgt, shadow m f ∈ src
  down : ∀ x ∈ src, ∀ y, E y x → y ∈ src
  size : ∀ x ∈ src, lengthNode m x ∈ src
  chart : ∀ x ∈ src, tableNode m x ∈ src
  short : ∀ (i : Stage κ) (f : Iio i → Node κ),
    (∀ a, f a ∈ src) → sequenceNode m i f ∈ src
  srcClosed : (plain m).Closed src
  tgtClosed : (pointwise m).Closed tgt

theorem samples (m : MeasureAt κ) (x : Node κ) : ∃ S : Samples m, x ∈ S.src := by
  let step := expand m x
  let s := unionAll step
  have h : Bounded s := bounded step m (expand_size m x)
  have someStep : ∃ p, step p ≤ s := by
    obtain ⟨i,_⟩ := (Eventually.of_forall (f := m.U) (fun _ => trivial)).exists
    exact ⟨_,already step i⟩
  have oneLeft (a : Node κ) (ha : a ∈ s.1) : ∃ p : Pool κ, a ∈ p.1 ∧ step p ≤ s := by
    obtain ⟨p,u,v⟩ := captured_left step m (mk_le_aleph0.trans_lt m.unc)
      (fun _ : Unit => a) (fun _ => ha)
    exact ⟨p,u (),v⟩
  have oneRight (f : Stream κ) (hf : f ∈ s.2) : ∃ p : Pool κ, f ∈ p.2 ∧ step p ≤ s := by
    obtain ⟨p,u,v⟩ := captured_right step m (mk_le_aleph0.trans_lt m.unc)
      (fun _ : Unit => f) (fun _ => hf)
    exact ⟨p,u (),v⟩
  obtain ⟨p,hp⟩ := someStep
  refine ⟨⟨s.1,s.2,h.1,h.2,hp.1 (.inl (.inl (.inr rfl))),hp.2 (.inl (.inl rfl)),
    ?_,?_,?_,?_,?_,?_,?_,?_⟩,hp.1 (.inl (.inl (.inl rfl)))⟩
  · intro a ha
    obtain ⟨p,u,v⟩ := oneLeft a ha
    exact v.2 (.inr ⟨⟨_,u⟩,rfl⟩)
  · intro f hf
    obtain ⟨p,u,v⟩ := oneRight f hf
    exact v.1 (.inr (.inr ⟨⟨_,u⟩,rfl⟩))
  · intro a ha y e
    obtain ⟨p,u,v⟩ := oneLeft a ha
    exact v.1 (.inr (.inl (.inl (.inl (.inl (mem_iUnion.mpr ⟨⟨_,u⟩,⟨⟨_,e⟩,rfl⟩⟩))))))
  · intro a ha
    obtain ⟨p,u,v⟩ := oneLeft a ha
    exact v.1 (.inr (.inl (.inl (.inl (.inr ⟨⟨_,u⟩,rfl⟩)))))
  · intro a ha
    obtain ⟨p,u,v⟩ := oneLeft a ha
    exact v.1 (.inr (.inl (.inl (.inr ⟨⟨_,u⟩,rfl⟩))))
  · intro i f hf
    obtain ⟨p,u,v⟩ := captured_left step m (MeasureAt.initial i) f hf
    exact v.1 (.inr (.inl (.inr (mem_iUnion.mpr ⟨i,⟨fun k => ⟨_,u k⟩,rfl⟩⟩))))
  · apply Ops.closed _ _ m
    intro Y size f hf
    obtain ⟨p,u,v⟩ := captured_left step m size f hf
    exact ⟨p.1,u,fun _ e => v.1 (.inl (.inr e))⟩
  apply Ops.closed _ _ m
  intro Y size f hf
  obtain ⟨p,u,v⟩ := captured_right step m size f hf
  exact ⟨p.2,u,fun _ e => v.2 (.inl (.inr e))⟩

end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
