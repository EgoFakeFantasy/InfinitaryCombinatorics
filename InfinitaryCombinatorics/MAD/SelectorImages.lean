import InfinitaryCombinatorics.MAD.SelectorAssembly
import InfinitaryCombinatorics.MAD.SelectorGeometry

/-!
# The simultaneous marked copies on the original blocks

The triple is a closed embedding, and the trace alone separates the
paths. All copies share the same original marked points whenever they
meet. The positive selection property holds on every large restriction
for the one ultrafilter fixed before the copies were chosen.
-/

namespace InfinitaryCombinatorics.MADTheory.SelectorCopies
open Set Filter Topology

variable {K : Type} [TopologicalSpace K] {C : FinSequence ℕ}
    {U A H : Set (Set ℕ)} {I : Set ℕ} {mark : U → K}
    {P : MarkedSelectorData C U I mark} {p : FreeUltra} (Q : SelectorCopies P p A H)

theorem triple_embedding (i : ℕ → Bool) : IsClosedEmbedding (P.triple ∘ Q.path i) :=
  (P.continuous_triple.comp (Q.continuous i)).isClosedEmbedding
    (P.triple_injective.comp (Q.injective i))

theorem trace_embedding (i : ℕ → Bool) : IsClosedEmbedding (P.restricted ∘ Q.path i) :=
  (P.continuous_restricted.comp (Q.continuous i)).isClosedEmbedding
    (P.restricted_injective.comp (Q.injective i))

theorem member_embedding (i : ℕ → Bool) : IsClosedEmbedding (P.a ∘ Q.path i) :=
  (P.continuous_a.comp (Q.continuous i)).isClosedEmbedding
    (P.injective_a.comp (Q.injective i))

theorem continuous_marks (i : ℕ → Bool) : Continuous (P.ψ ∘ Q.path i) :=
  P.continuous_ψ.comp (Q.continuous i)

theorem marked (i x : ℕ → Bool) (hx : x ∈ FiniteOnes) :
    ∃ b ∈ P.stock, P.member (Q.path i x) = b.val ∧ P.ψ (Q.path i x) = mark b :=
  P.marked ((Q.finite i x).mpr hx)

theorem image_overlap {Y : Type} {f : (ℕ → Bool) → Y} (inj : Function.Injective f)
    {i j : ℕ → Bool} (ne : i ≠ j) :
    (range (f ∘ Q.path i) ∩ range (f ∘ Q.path j)).Finite ∧
      range (f ∘ Q.path i) ∩ range (f ∘ Q.path j) ⊆ f '' FiniteOnes := by
  rw [range_comp,range_comp,← image_inter inj]
  exact ⟨(Q.overlap i j ne).1.image f,image_mono (Q.overlap i j ne).2⟩

theorem triple_overlap {i j : ℕ → Bool} (ne : i ≠ j) :
    (range (P.triple ∘ Q.path i) ∩ range (P.triple ∘ Q.path j)).Finite ∧
      range (P.triple ∘ Q.path i) ∩ range (P.triple ∘ Q.path j) ⊆ P.triple '' FiniteOnes :=
  Q.image_overlap P.triple_injective ne

theorem trace_overlap {i j : ℕ → Bool} (ne : i ≠ j) :
    (range (P.restricted ∘ Q.path i) ∩ range (P.restricted ∘ Q.path j)).Finite ∧
      range (P.restricted ∘ Q.path i) ∩ range (P.restricted ∘ Q.path j) ⊆
        P.restricted '' FiniteOnes :=
  Q.image_overlap P.restricted_injective ne

theorem eventually_different (i : ℕ → Bool) {x y : ℕ → Bool} (ne : x ≠ y) :
    {n : P.D | P.selected (Q.path i x) n = P.selected (Q.path i y) n}.Finite :=
  P.selected_eq_finite ((Q.injective i).ne ne)

theorem eventually_different_across {i j x : ℕ → Bool} (ne : i ≠ j)
    (hx : x ∉ FiniteOnes) (y : ℕ → Bool) :
    {n : P.D | P.selected (Q.path i x) n = P.selected (Q.path j y) n}.Finite := by
  apply P.selected_eq_finite
  intro eq
  exact hx ((Q.finite i x).mp ((Q.overlap i j ne).2 ⟨mem_range_self x,y,eq.symm⟩))

theorem selected_misses (i x : ℕ → Bool) (hx : x ∉ FiniteOnes)
    (b : Set ℕ) (hb : b ∈ A) :
    Subtype.val '' {n : P.D | (P.selected (Q.path i x) n).val ∈ b} ∉ p.val := by
  rw [P.selected_hits]
  exact Q.misses i x hx b hb

/-- The index set in the image is precisely the part of D lying in V. -/
theorem selected_positive (i x : ℕ → Bool) (hx : x ∉ FiniteOnes)
    (V : Set ℕ) (hv : V ∈ p.val) :
    ¬ InIdeal A ((fun n : P.D => (P.selected (Q.path i x) n).val) '' {n | n.val ∈ V}) := by
  rw [P.selected_image]
  exact Q.positive i x hx V hv

theorem member_inIdeal_iff (i x : ℕ → Bool) :
    InIdeal A (P.member (Q.path i x)) ↔ x ∈ FiniteOnes := by
  constructor
  · intro h
    by_contra hx
    apply Q.positive i x hx univ univ_mem
    apply h.mono
    rintro _ ⟨k,_,rfl⟩
    exact P.hit _ k
  intro hx
  obtain ⟨b,_,eq,_⟩ := Q.marked i x hx
  rw [eq]
  exact inIdeal_of_mem (Q.inc b.property)

theorem member_iff (i x : ℕ → Bool) :
    P.member (Q.path i x) ∈ U ↔ x ∈ FiniteOnes := by
  refine ⟨fun h => (Q.member_inIdeal_iff i x).mp (inIdeal_of_mem (Q.inc h)),?_⟩
  intro hx
  obtain ⟨b,_,eq,_⟩ := Q.marked i x hx
  rw [eq]
  exact b.property

theorem old_trace_iff (i x : ℕ → Bool) :
    P.indices (Q.path i x) ∈ (fun b => I ∩ R0.trace C b) '' A ↔ x ∈ FiniteOnes := by
  constructor
  · rintro ⟨b,hb,eq⟩
    by_contra hx
    exact Q.missing i x hx b hb eq.symm
  intro hx
  obtain ⟨b,_,eq,_⟩ := Q.marked i x hx
  exact ⟨b.val,Q.inc b.property,by rw [P.indices_eq,eq]⟩

end InfinitaryCombinatorics.MADTheory.SelectorCopies
