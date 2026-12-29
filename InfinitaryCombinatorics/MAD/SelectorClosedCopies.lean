import InfinitaryCombinatorics.MAD.SelectorImages
import InfinitaryCombinatorics.MAD.MarkedRationals
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Relative closedness of the two finite-input images

The member image is closed in the whole generated ideal. The trace
image is closed in the space of all original traces coded on I. In
each case the closed subspace is homeomorphic to the rationals.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Topology

/-- A closed embedding with an exact finite-support test, including
when the ambient product is indexed by an arbitrary subset of ℕ. -/
theorem closed_rat_image {Y : Type} [TopologicalSpace Y] {E : Set Y}
    {f : (ℕ → Bool) → Y} (emb : IsClosedEmbedding f)
    (test : ∀ x, f x ∈ E ↔ x ∈ FiniteOnes) :
    ∃ W : Set E, Subtype.val '' W = f '' FiniteOnes ∧ IsClosed W ∧ Nonempty (W ≃ₜ ℚ) := by
  have into : MapsTo f FiniteOnes E := fun x m => (test x).mpr m
  let g : FiniteOnes → E := into.restrict
  have ge : IsEmbedding g := emb.isEmbedding.restrict into
  obtain ⟨e⟩ := homeomorph_rat_of_countable_crowded (f := id) IsEmbedding.id
    countable_finiteOnes ⟨fun _ => false,by simp [FiniteOnes]⟩ preperfect_finiteOnes
  refine ⟨range g,?_,?_,⟨ge.toHomeomorph.symm.trans e⟩⟩
  · apply Subset.antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,mem_range_self ⟨x,hx⟩,rfl⟩
  have eq : range g = (Subtype.val : E → Y) ⁻¹' range f := by
    apply Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact mem_range_self x.val
    rintro y ⟨x,h⟩
    exact ⟨⟨x,(test x).mp (h.symm ▸ y.property)⟩,Subtype.ext h⟩
  rw [eq]
  exact emb.isClosed_range.preimage continuous_subtypeVal

/-- All the traces of A, with the relative topology inherited from the
product indexed by I. -/
def restrictedTraceCodes (C : FinSequence ℕ) (I : Set ℕ) (A : Set (Set ℕ)) :
    Set (I → Bool) :=
  {z | Subtype.val '' {n : I | z n = true} ∈ (fun b => I ∩ R0.trace C b) '' A}

namespace SelectorCopies

variable {K : Type} [TopologicalSpace K] {C : FinSequence ℕ}
    {U A H : Set (Set ℕ)} {I : Set ℕ} {mark : U → K}
    {P : MarkedSelectorData C U I mark} {p : FreeUltra} (Q : SelectorCopies P p A H)

theorem old_restricted_iff (i x : ℕ → Bool) :
    P.restricted (Q.path i x) ∈ restrictedTraceCodes C I A ↔ x ∈ FiniteOnes := by
  let y := Q.path i x
  have eq : Subtype.val '' {n : I | P.restricted y n = true} = P.indices y := by
    apply Subset.antisymm
    · rintro _ ⟨n,h,rfl⟩
      exact h
    intro n h
    have mem : n ∈ I := ((P.indices_eq y).subset h).1
    exact ⟨⟨n,mem⟩,h,rfl⟩
  change Subtype.val '' {n : I | P.restricted y n = true} ∈
    (fun b => I ∩ R0.trace C b) '' A ↔ _
  rw [eq]
  exact Q.old_trace_iff i x

theorem member_closed_rat (i : ℕ → Bool) :
    ∃ W : Set (adCodes {b | InIdeal A b}),
      Subtype.val '' W = (P.a ∘ Q.path i) '' FiniteOnes ∧ IsClosed W ∧
      W.Countable ∧ W.Nonempty ∧ Preperfect W ∧ Nonempty (W ≃ₜ ℚ) :=
  closed_rat_of_finiteOnes (P.continuous_a.comp (Q.continuous i))
    (P.injective_a.comp (Q.injective i)) (Q.member_inIdeal_iff i)

theorem trace_closed_rat (i : ℕ → Bool) :
    ∃ W : Set (restrictedTraceCodes C I A),
      Subtype.val '' W = (P.restricted ∘ Q.path i) '' FiniteOnes ∧
      IsClosed W ∧ Nonempty (W ≃ₜ ℚ) :=
  closed_rat_image (Q.trace_embedding i) (Q.old_restricted_iff i)

end SelectorCopies
end InfinitaryCombinatorics.MADTheory
