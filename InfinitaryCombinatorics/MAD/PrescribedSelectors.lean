import InfinitaryCombinatorics.MAD.PrescribedDepth
import InfinitaryCombinatorics.MAD.SelectorPointWidths
import InfinitaryCombinatorics.MAD.AlignedSelectors

/-!
# Positive selectors at a prescribed ultrafilter

The tree and the ultrafilter on the original blocks are both given.
Only members whose widths tend to infinity at that ultrafilter enter
the covering-number hypothesis.
-/

namespace InfinitaryCombinatorics.MADTheory.SelectorTree
open Set Filter Invariants Cardinal SelectorExceptions

variable {C : FinSequence ℕ} {U A : Set (Set ℕ)} (T : SelectorTree C U)

/-- All widths tending to infinity on p belong to active old traces.
The inclusion does not need the large-range assumption. -/
theorem unboundedAt_subset_active (p : FreeUltra) (A : Set (Set ℕ)) :
    T.unboundedAt p A ⊆ {b ∈ A | R0.trace C b ∈ p.val} := by
  rintro b ⟨hb,wide⟩
  refine ⟨hb,mem_of_superset (f := (p.val : Filter ℕ)) (wide 0) ?_⟩
  rintro _ ⟨k,hk,rfl⟩
  have pos : 0 < (b ∩ T.points k).encard := by
    simpa only [Nat.cast_zero] using (show (↑(0 : ℕ) : ENat) < (b ∩ T.points k).encard from hk)
  exact (encard_pos.mp pos).mono (inter_subset_inter Subset.rfl (T.points_subset k))

/-- Prescribe the ultrafilter before thinning the Cantor domain. -/
theorem selector_exceptions_fixed (inc : U ⊆ A) (ha : ADFamily A)
    (p : FreeUltra) (large : range T.n ∈ p.val)
    (wide : #(T.unboundedAt p A) < covDfin) (small : #{b ∈ A | R0.trace C b ∈ p.val} < 𝔠) :
    ∃ d : (ℕ → Bool) → ℕ → Bool, Continuous d ∧ Function.Injective d ∧
      (∀ x, d x ∈ FiniteOnes ↔ x ∈ FiniteOnes) ∧
      ∃ E : Set (ℕ → Bool), #E < 𝔠 ∧ ∀ x, x ∉ FiniteOnes → x ∉ E →
        (∀ b ∈ A, T.n '' (T.select (d x) ⁻¹' b) ∉ p.val) ∧
        ∀ H ∈ p.val, ¬ InIdeal A (T.select (d x) '' (T.n ⁻¹' H)) := by
  let q := T.levels p large
  have sub : T.unboundedAt p A ⊆ A := fun _ h => h.1
  obtain ⟨l,mono,avoid⟩ := T.align_fixed inc ha q sub wide
  obtain ⟨d,cont,inj,supp,finite⟩ := cantor_copy_on mono.injective
  refine ⟨d,cont,inj,finite,_,T.bounded_exceptions large small inj,?_⟩
  intro x inf clean
  have sparse : {j | d x j = true} ⊆ range l := by
    rw [supp]
    exact image_subset_range _ _
  have many : {j | d x j = true}.Infinite := fun h => inf ((finite x).mp h)
  have miss (b) (hb : b ∈ A) (hit : T.select (d x) ⁻¹' b ∈ q.val) : False := by
    by_cases high : b ∈ T.unboundedAt p A
    · exact avoid _ many sparse b high hit
    exact clean ⟨b,hb,high,(T.mem_levels large _).mp hit⟩
  refine ⟨fun b hb hit => miss b hb ((T.mem_levels large _).mpr hit),?_⟩
  intro H hH
  have pull : T.n ⁻¹' H ∈ q.val := by
    apply (T.mem_levels large _).mpr
    rw [image_preimage_eq_inter_range]
    exact inter_mem hH large
  exact (not_inIdeal_iff (p := q) (T.select_injective (d x))).mpr miss _ pull

end InfinitaryCombinatorics.MADTheory.SelectorTree
