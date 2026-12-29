import InfinitaryCombinatorics.MAD.SmallTraceLimit

/-!
# An exact cost test for arbitrary Fσ ideals

Fix any sequence of finite tests as in FSigma.blockers. On a domain
where finite sets of values have small preimage, a positive trace on
an exhaustive set exists precisely when each test has witnesses with
arbitrarily small image cost. No size bound on the witnesses is required.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set MADTheory
open scoped ENNReal

def VanishingCost (φ : Set ℕ → ℝ≥0∞) (p : ℕ → ℕ) (X : Set ℕ)
    (F : ℕ → Set (Finset ℕ)) : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ t ∈ F k, (t : Set ℕ) ⊆ X ∧ φ (p '' (t : Set ℕ)) ≤ ε

namespace IsSubmeasure
variable {φ : Set ℕ → ℝ≥0∞} (h : IsSubmeasure φ) {J : SetIdeal ℕ}
    {p : ℕ → ℕ} {X : Set ℕ} {F : ℕ → Set (Finset ℕ)}

theorem exists_small_trace_iff (sc : LowerSC φ)
    (test : ∀ s : Set ℕ, Positive J s ↔ ∀ k, ∃ t ∈ F k, (t : Set ℕ) ⊆ s)
    (avoid : ∀ D : Set ℕ, D.Finite → J.Small (· ∈ (X ∩ p ⁻¹' D : Set ℕ))) :
    (∃ E : Set ℕ, h.exh.Small (· ∈ E) ∧ Positive J (X ∩ p ⁻¹' E)) ↔
      VanishingCost φ p X F := by
  constructor
  · rintro ⟨E,sm,pos⟩ k ε pe
    obtain ⟨N,cap⟩ := sm ε pe
    have tail : Positive J (X ∩ p ⁻¹' (E \ Iio N)) := by
      intro bad
      apply pos
      apply J.subset_small (J.union_small (avoid _ (finite_Iio N)) bad)
      intro x m
      exact (Classical.em (p x < N)).imp (fun l => ⟨m.1,l⟩) (fun r => ⟨m.1,m.2,r⟩)
    obtain ⟨t,mem,sub⟩ := (test _).mp tail k
    refine ⟨t,mem,sub.trans inter_subset_left,le_trans (h.mono ?_) cap⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (sub hx).2
  intro cost
  obtain ⟨δ,positive,total⟩ := ENNReal.exists_pos_sum_of_countable
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  choose t mem sub cap using fun k => cost k (δ k) (ENNReal.coe_pos.mpr (positive k))
  let T (k) := p '' (t k : Set ℕ)
  have finite : (∑' k, φ (T k)) ≠ ∞ :=
    ((tsum_le_tsum cap).trans_lt (total.trans ENNReal.one_lt_top)).ne
  refine ⟨⋃ k, T k,h.sum_exh sc T (fun k => h.finite_exh ((t k).finite_toSet.image p)) finite,
    (test _).mpr fun k => ⟨t k,mem k,fun x m => ?_⟩⟩
  exact ⟨sub k m,mem_iUnion.mpr ⟨k,mem_image_of_mem p m⟩⟩

/-- The finite-fibre test is part of this equivalence, so the map
itself may be arbitrary. The second test is a single uniform cost gap. -/
theorem katetovMap_exh_iff (sc : LowerSC φ)
    (test : ∀ s : Set ℕ, Positive J s ↔ ∀ k, ∃ t ∈ F k, (t : Set ℕ) ⊆ s) :
    KatetovMap h.exh (J.localize (· ∈ X)) p ↔
      (∀ D : Set ℕ, D.Finite → J.Small (· ∈ (X ∩ p ⁻¹' D : Set ℕ))) ∧
      ∃ k : ℕ, ∃ ε : ℝ≥0∞, 0 < ε ∧
        ∀ t ∈ F k, (t : Set ℕ) ⊆ X → ε < φ (p '' (t : Set ℕ)) := by
  have eq : KatetovMap h.exh (J.localize (· ∈ X)) p ↔
      ¬ ∃ E : Set ℕ, h.exh.Small (· ∈ E) ∧ Positive J (X ∩ p ⁻¹' E) := by
    constructor
    · rintro map ⟨E,sm,pos⟩
      apply pos
      rw [inter_comm]
      exact map E sm
    intro none E sm
    change J.Small (· ∈ (p ⁻¹' E ∩ X : Set ℕ))
    rw [inter_comm]
    exact by_contra fun pos => none ⟨E,sm,pos⟩
  constructor
  · intro map
    have avoid (D : Set ℕ) (fin : D.Finite) : J.Small (· ∈ (X ∩ p ⁻¹' D : Set ℕ)) := by
      rw [inter_comm]
      exact map D (h.finite_exh fin)
    have gap : ¬ VanishingCost φ p X F :=
      fun cost => eq.mp map ((h.exists_small_trace_iff sc test avoid).mpr cost)
    unfold VanishingCost at gap
    push Not at gap
    exact ⟨avoid,gap⟩
  rintro ⟨avoid,k,ε,pe,gap⟩
  refine eq.mpr fun found => ?_
  obtain ⟨t,mem,sub,cap⟩ := (h.exists_small_trace_iff sc test avoid).mp found k ε pe
  exact (gap t mem sub).not_ge cap

/-- Each finite test can be made inexpensive inside every positive
domain exactly when small-image sets are dense. -/
theorem dense_image_iff (sc : LowerSC φ)
    (test : ∀ s : Set ℕ, Positive J s ↔ ∀ k, ∃ t ∈ F k, (t : Set ℕ) ⊆ s)
    (avoid : ∀ D : Set ℕ, D.Finite → J.Small (· ∈ p ⁻¹' D)) :
    DenseSmall J (h.exh.restrictAlong p) ↔
      ∀ Z : Set ℕ, Positive J Z → VanishingCost φ p Z F := by
  have trace_iff (Z : Set ℕ) := h.exists_small_trace_iff sc test
    (X := Z) (p := p) (fun D fin => J.subset_small (avoid D fin) fun _ m => m.2)
  constructor
  · intro dense Z hz
    obtain ⟨Y,sub,pos,sm⟩ := dense _ hz
    exact (trace_iff Z).mp ⟨p '' Y,(small_restrictAlong_iff _ _ _).mp sm,
      fun bad => pos (J.subset_small bad fun _ m => ⟨sub m,mem_image_of_mem p m⟩)⟩
  intro cost Z hz
  obtain ⟨E,sm,pos⟩ := (trace_iff Z).mpr (cost Z hz)
  exact ⟨_,inter_subset_left,pos,(small_restrictAlong_iff _ _ _).mpr
    (h.exh.subset_small sm fun _ m => image_preimage_subset p E (image_mono inter_subset_right m))⟩

/-- A single set of a prescribed cost can handle all the tests and all
earlier deletions. Arbitrary test sizes and overlapping blocks are allowed. -/
theorem countable_small_trace_iff (sc : LowerSC φ)
    {K : ℕ → SetIdeal ℕ} {G : ℕ → ℕ → Set (Finset ℕ)}
    {u : ℕ → ℕ → ℕ} {D : ℕ → Set ℕ}
    (test : ∀ i, ∀ s : Set ℕ, Positive (K i) s ↔ ∀ k, ∃ t ∈ G i k, (t : Set ℕ) ⊆ s)
    (avoid : ∀ i, ∀ B : Set ℕ, B.Finite → (K i).Small (· ∈ (D i ∩ u i ⁻¹' B : Set ℕ)))
    (old : ℕ → Set ℕ) (small : ∀ n, h.exh.Small (· ∈ old n))
    {ε : ℝ≥0∞} (pe : 0 < ε) :
    (∃ E : Set ℕ, h.exh.Small (· ∈ E) ∧ φ E ≤ ε ∧ (∀ n, AlmostSubset (old n) E) ∧
      ∀ i, Positive (K i) (D i ∩ u i ⁻¹' E)) ↔
      ∀ i, VanishingCost φ (u i) (D i) (G i) := by
  constructor
  · rintro ⟨E,sm,_,_,pos⟩ i
    exact (h.exists_small_trace_iff sc (test i) (avoid i)).mp ⟨E,sm,pos i⟩
  intro cost
  obtain ⟨E,sm,sub,keep⟩ := (h.pIdeal_exh sc).small_trace_limit avoid
    (fun i => (h.exists_small_trace_iff sc (test i) (avoid i)).mpr (cost i)) old small
  exact h.limit_budget sm sub keep pe

/-- A uniform hypothesis on positive subdomains transfers the countable
construction to extensions by arbitrary almost disjoint families.
No tallness assumption on the exhaustive ideal is needed here. -/
theorem small_generated_traces_of_cost (sc : LowerSC φ)
    {K : ℕ → SetIdeal ℕ} {G : ℕ → ℕ → Set (Finset ℕ)} {A : ℕ → Set (Set ℕ)}
    {u : ℕ → ℕ → ℕ} {D : ℕ → Set ℕ}
    (test : ∀ i, ∀ s : Set ℕ, Positive (K i) s ↔ ∀ k, ∃ t ∈ G i k, (t : Set ℕ) ⊆ s)
    (adm : ∀ i, Admissible (K i)) (ad : ∀ i, ADMod (K i) (A i))
    (fto : ∀ i, FiniteToOne (u i))
    (cost : ∀ i, ∀ Z : Set ℕ, Positive (K i) Z → VanishingCost φ (u i) Z (G i))
    (live : ∀ i, Positive (generatedMod (K i) (A i)) (D i))
    (old : ℕ → Set ℕ) (small : ∀ n, h.exh.Small (· ∈ old n))
    {ε : ℝ≥0∞} (pe : 0 < ε) :
    ∃ E : Set ℕ, h.exh.Small (· ∈ E) ∧ φ E ≤ ε ∧ (∀ n, AlmostSubset (old n) E) ∧
      ∀ i, Positive (generatedMod (K i) (A i)) (D i ∩ u i ⁻¹' E) := by
  have pi := h.pIdeal_exh sc
  have dense (i) : DenseSmall (generatedMod (K i) (A i)) (h.exh.restrictAlong (u i)) := by
    have low := (h.dense_image_iff sc (test i) (p := u i)
      (fun _ fin => (adm i).finite_small (fto i _ fin))).mpr (cost i)
    exact low.generated (adm i) (pi.restrictAlong (fto i)) (ad i)
  have good (i) : Admissible (generatedMod (K i) (A i)) :=
    generatedMod_admissible (adm i) fun sm =>
      live i ((generatedMod (K i) (A i)).subset_small sm fun _ _ => trivial)
  obtain ⟨E,sm,sub,keep⟩ := pi.small_trace_limit_of_dense good fto dense live old small
  exact h.limit_budget sm sub keep pe

end IsSubmeasure
end InfinitaryCombinatorics.SetIdeal
