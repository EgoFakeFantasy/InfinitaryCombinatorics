import InfinitaryCombinatorics.MAD.SelectorData
import InfinitaryCombinatorics.MAD.SelectorExceptions
import InfinitaryCombinatorics.MAD.CantorAvoidance

/-!
# Simultaneous selection after removing the exceptional paths

Keep the original tree and the given ultrafilter. Remove three small
sets of paths at once, accounting for old traces, forbidden traces and
selector exceptions. The same lemma applies to either choice of the
ultrafilter.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Cardinal

variable {K : Type} [TopologicalSpace K] {C : FinSequence ℕ}
  {U A H : Set (Set ℕ)} {I : Set ℕ} {mark : U → K}

/-- A family indexed by Cantor space, using one marked tree and one
ultrafilter on the original block indices. -/
structure SelectorCopies (P : MarkedSelectorData C U I mark) (p : FreeUltra)
    (A H : Set (Set ℕ)) where
  inc : U ⊆ A
  large : P.D ∈ p.val
  path : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool
  continuous : ∀ i, Continuous (path i)
  injective : ∀ i, Function.Injective (path i)
  finite : ∀ i x, path i x ∈ FiniteOnes ↔ x ∈ FiniteOnes
  overlap : ∀ i j, i ≠ j → (range (path i) ∩ range (path j)).Finite ∧
    range (path i) ∩ range (path j) ⊆ FiniteOnes
  missing : ∀ i, ∀ x ∉ FiniteOnes, ∀ b ∈ A, P.indices (path i x) ≠ I ∩ R0.trace C b
  avoid : ∀ i, ∀ x ∉ FiniteOnes, P.indices (path i x) ∉ H
  misses : ∀ i, ∀ x ∉ FiniteOnes, ∀ b ∈ A,
    P.tree.n '' (P.tree.select (path i x) ⁻¹' b) ∉ p.val
  positive : ∀ i, ∀ x ∉ FiniteOnes, ∀ V ∈ p.val,
    ¬ InIdeal A (P.tree.select (path i x) '' (P.tree.n ⁻¹' V))

namespace MarkedSelectorData

variable (P : MarkedSelectorData C U I mark)

/-- All subsequent copies can be obtained from any parametrization on
which the exceptional paths for the given ultrafilter form a small set. -/
theorem assemble (inc : U ⊆ A) (p : FreeUltra) (large : range P.tree.n ∈ p.val)
    (small : #{b ∈ A | R0.trace C b ∈ p.val} < 𝔠) (few : #H < 𝔠)
    (ex : ∃ d : (ℕ → Bool) → ℕ → Bool, Continuous d ∧ Function.Injective d ∧
      (∀ x, d x ∈ FiniteOnes ↔ x ∈ FiniteOnes) ∧
      ∃ E : Set (ℕ → Bool), #E < 𝔠 ∧ ∀ x, x ∉ FiniteOnes → x ∉ E →
        (∀ b ∈ A, P.tree.n '' (P.tree.select (d x) ⁻¹' b) ∉ p.val) ∧
        ∀ V ∈ p.val, ¬ InIdeal A (P.tree.select (d x) '' (P.tree.n ⁻¹' V))) :
    Nonempty (SelectorCopies P p A H) := by
  obtain ⟨d,cd,di,df,E,sm,good⟩ := ex
  let t := P.indices ∘ d
  have ti : Function.Injective t := P.indices_injective.comp di
  have live (x) : t x ∈ p.val :=
    mem_of_superset (f := (p.val : Filter ℕ)) large (P.common (d x))
  let B := {x | ∃ b ∈ A, t x = I ∩ R0.trace C b}
  have eb : #B < 𝔠 := SelectorExceptions.old_traces_lt (I := I) (p := p) ti live small
  have eh : #(t ⁻¹' H) < 𝔠 := by
    rw [← mk_image_eq_of_injOn t _ ti.injOn]
    exact (mk_le_mk_of_subset (image_preimage_subset t H)).trans_lt few
  let bad := E ∪ (B ∪ t ⁻¹' H)
  have bound : #bad < 𝔠 :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum sm
      ((mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum eb eh)))
  obtain ⟨g,ok,pairs⟩ := cantor_avoid_small bound
  have clean (i x) (hx : x ∉ FiniteOnes) : g i x ∉ bad := (ok i).2.2.2 _ hx
  have fresh (i x) (hx : x ∉ FiniteOnes) : g i x ∉ FiniteOnes :=
    fun h => hx (((ok i).2.2.1 x).mp h)
  refine ⟨⟨inc,large,(fun i => d ∘ g i),
    (fun i => cd.comp (ok i).1),(fun i => di.comp (ok i).2.1),
    (fun i x => (df (g i x)).trans ((ok i).2.2.1 x)),?_,?_,?_,?_,?_⟩⟩
  · intro i j ne
    rw [range_comp,range_comp,← image_inter di]
    refine ⟨(pairs i j ne).1.image d,?_⟩
    rintro _ ⟨x,h,rfl⟩
    exact (df x).mpr ((pairs i j ne).2 h)
  · intro i x hx b hb eq
    exact clean i x hx (Or.inr (Or.inl ⟨b,hb,eq⟩))
  · intro i x hx h
    exact clean i x hx (Or.inr (Or.inr h))
  · intro i x hx
    exact (good _ (fresh i x hx) (fun h => clean i x hx (Or.inl h))).1
  intro i x hx
  exact (good _ (fresh i x hx) (fun h => clean i x hx (Or.inl h))).2

end MarkedSelectorData
end InfinitaryCombinatorics.MADTheory
