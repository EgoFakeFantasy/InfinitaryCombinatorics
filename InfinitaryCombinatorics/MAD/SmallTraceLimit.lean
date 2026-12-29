import InfinitaryCombinatorics.MAD.SmallPacketExtensions
import InfinitaryCombinatorics.MAD.TriangleDual
import InfinitaryCombinatorics.Filters.Summable

/-!
# A common small set for countably many positive traces

The countable step keeps earlier small sets modulo finite error. The
new traces survive every further enlargement modulo finite, so one
may first discard a finite initial segment to meet a numerical budget.
A filter extending the dual keeps all of its old sets after this cut.
-/

namespace InfinitaryCombinatorics
open Set SetIdeal Filter MADTheory
open scoped ENNReal NNReal

namespace SetIdeal
variable {L : SetIdeal ℕ} {K : ℕ → SetIdeal ℕ} {p : ℕ → ℕ → ℕ}
  {X : ℕ → Set ℕ}

/-- Finite sets of values need only have small inverse images on the
specified domain. No regularity of the individual tests is assumed. -/
theorem PIdeal.small_trace_limit (pi : PIdeal L)
    (avoid : ∀ i, ∀ F : Set ℕ, F.Finite → (K i).Small (· ∈ (X i ∩ p i ⁻¹' F : Set ℕ)))
    (each : ∀ i, ∃ V : Set ℕ, L.Small (· ∈ V) ∧ Positive (K i) (X i ∩ p i ⁻¹' V))
    (old : ℕ → Set ℕ) (small : ∀ n, L.Small (· ∈ old n)) :
    ∃ E : Set ℕ, L.Small (· ∈ E) ∧ (∀ n, AlmostSubset (old n) E) ∧
      ∀ V : Set ℕ, AlmostSubset E V → ∀ i, Positive (K i) (X i ∩ p i ⁻¹' V) := by
  choose D sm good using each
  obtain ⟨E,se,sub⟩ := pi (fun n => old n ∪ D n) (fun n => L.union_small (small n) (sm n))
  have left (n) : AlmostSubset (old n) E :=
    (almostSubset_of_subset subset_union_left).trans (sub n)
  refine ⟨E,se,left,fun V inc i bad => ?_⟩
  have few : (D i \ V).Finite :=
    ((almostSubset_of_subset subset_union_right).trans (sub i)).trans inc
  apply good i
  apply (K i).subset_small ((K i).union_small bad (avoid i _ few))
  intro x hx
  exact (Classical.em (p i x ∈ V)).imp (fun m => ⟨hx.1,m⟩) (fun m => ⟨hx.1,hx.2,m⟩)

/-- The test ideals and the maps may both vary with the stage. -/
theorem PIdeal.small_trace_limit_of_dense (pi : PIdeal L)
    (adm : ∀ i, Admissible (K i)) (fto : ∀ i, FiniteToOne (p i))
    (dense : ∀ i, DenseSmall (K i) (L.restrictAlong (p i)))
    (live : ∀ i, Positive (K i) (X i))
    (old : ℕ → Set ℕ) (small : ∀ n, L.Small (· ∈ old n)) :
    ∃ E : Set ℕ, L.Small (· ∈ E) ∧ (∀ n, AlmostSubset (old n) E) ∧
      ∀ V : Set ℕ, AlmostSubset E V → ∀ i, Positive (K i) (X i ∩ p i ⁻¹' V) := by
  refine pi.small_trace_limit (K := K) (X := X) (p := p)
    (fun i _ fin => (adm i).finite_small ((fto i _ fin).subset inter_subset_right))
    (fun i => ?_) old small
  obtain ⟨Y,sub,pos,sm⟩ := dense i _ (live i)
  exact ⟨p i '' Y,(small_restrictAlong_iff _ _ _).mp sm,fun bad =>
    pos ((K i).subset_small bad fun _ m => ⟨sub m,mem_image_of_mem _ m⟩)⟩

/-- Every old member of any filter extending the dual persists literally
after removing a small set. This applies to a prescribed ultrafilter. -/
theorem keep_filter_of_small {E : Set ℕ} (sm : L.Small (· ∈ E))
    {F : Filter ℕ} (extendsDual : F ≤ dual L) {U : Set ℕ} (mem : U ∈ F) :
    U \ E ∈ F := by
  have co : Eᶜ ∈ dual L := by rwa [mem_dual,compl_compl]
  exact F.inter_sets mem (extendsDual co)

/-- Cut off a finite initial segment to meet the requested budget.
Any property stable under enlargements modulo finite is preserved. -/
theorem IsSubmeasure.limit_budget {φ : Set ℕ → ℝ≥0∞} (h : IsSubmeasure φ)
    {E : Set ℕ} (sm : h.exh.Small (· ∈ E))
    {old : ℕ → Set ℕ} (sub : ∀ n, AlmostSubset (old n) E)
    {P : Set ℕ → Prop} (keep : ∀ V : Set ℕ, AlmostSubset E V → P V)
    {ε : ℝ≥0∞} (pe : 0 < ε) :
    ∃ V : Set ℕ, h.exh.Small (· ∈ V) ∧ φ V ≤ ε ∧ (∀ n, AlmostSubset (old n) V) ∧ P V := by
  obtain ⟨N,cap⟩ := sm ε pe
  have tail : AlmostSubset E (E \ Iio N) := (finite_Iio N).subset
    fun _ m => by_contra fun out => m.2 ⟨m.1,out⟩
  exact ⟨E \ Iio N,h.exh.subset_small sm fun _ m => m.1,cap,
    fun n => (sub n).trans tail,keep _ tail⟩

end SetIdeal

namespace MADTheory
variable {J : ℕ → SetIdeal ℕ} {A : ℕ → Set (Set ℕ)}
  {p : ℕ → ℕ → ℕ} {X : ℕ → Set ℕ}

/-- The same cut services countably many different generated ideals.
It may have arbitrarily small submeasure. -/
theorem small_trace_limit_exh {φ : Set ℕ → ℝ≥0∞} (h : IsSubmeasure φ)
    (sc : LowerSC φ) (adm : Admissible h.exh) (tall : Tall h.exh)
    (hj : ∀ i, Admissible (J i)) (test : ∀ i, BoundedBlockers (J i))
    (ha : ∀ i, ADMod (J i) (A i)) (fto : ∀ i, FiniteToOne (p i))
    (live : ∀ i, Positive (generatedMod (J i) (A i)) (X i))
    (old : ℕ → Set ℕ) (small : ∀ n, h.exh.Small (· ∈ old n))
    {ε : ℝ≥0∞} (pe : 0 < ε) :
    ∃ E : Set ℕ, h.exh.Small (· ∈ E) ∧ φ E ≤ ε ∧ (∀ n, AlmostSubset (old n) E) ∧
      ∀ i, Positive (generatedMod (J i) (A i)) (X i ∩ p i ⁻¹' E) := by
  have pi := h.pIdeal_exh sc
  have good (i) : Admissible (generatedMod (J i) (A i)) :=
    generatedMod_admissible (hj i) fun sm =>
      live i ((generatedMod (J i) (A i)).subset_small sm fun _ _ => trivial)
  obtain ⟨E,sm,sub,keep⟩ := pi.small_trace_limit_of_dense good fto
    (fun i => (ha i).dense_image (hj i) (test i) adm tall pi (p i)) live old small
  exact h.limit_budget sm sub keep pe

/-- For bounded width the blocks can overlap and need not be finite.
All filters extending the dual of the summable ideal keep their old sets. -/
theorem width_limit_summable {C : ℕ → ℕ → Set ℕ} {w : ℕ → ℝ≥0}
    (proper : (summableIdeal w).IsProper) (tall : Tall (summableIdeal w))
    (ha : ∀ i, ADMod (blockWidth (C i)) (A i)) (fto : ∀ i, FiniteToOne (p i))
    (live : ∀ i, Positive (generatedMod (blockWidth (C i)) (A i)) (X i))
    (old : ℕ → Set ℕ) (small : ∀ n, (summableIdeal w).Small (· ∈ old n))
    {ε : ℝ≥0∞} (pe : 0 < ε) :
    ∃ E : Set ℕ, (summableIdeal w).Small (· ∈ E) ∧ weight w E ≤ ε ∧
      (∀ n, AlmostSubset (old n) E) ∧
      (∀ i, Positive (generatedMod (blockWidth (C i)) (A i)) (X i ∩ p i ⁻¹' E)) ∧
      ∀ q : FreeUltra, (q.val : Filter ℕ) ≤ dual (summableIdeal w) →
        ∀ U ∈ q.val, U \ E ∈ q.val := by
  rw [summable_eq_exh] at proper tall small ⊢
  have hj (i) : Admissible (blockWidth (C i)) := blockWidth_admissible fun sm =>
    live i (le_generatedMod _ _ _ ((blockWidth (C i)).subset_small sm fun _ _ => trivial))
  have adm : Admissible (weight_submeasure w).exh :=
    ⟨proper,fun n => (weight_submeasure w).finite_exh (finite_singleton n)⟩
  obtain ⟨E,sm,cap,sub,hit⟩ := small_trace_limit_exh (weight_submeasure w)
    (weight_lsc w) adm tall hj (fun i => blockWidth_boundedBlockers (C i)) ha fto
    live old small pe
  exact ⟨E,sm,cap,sub,hit,fun _ le _ mem => keep_filter_of_small sm le mem⟩

end MADTheory

namespace FreeUltra

/-- A designated point can be kept through every small deletion exactly
when it extends the dual. This is an additional condition on that point. -/
theorem keep_small_iff (J : SetIdeal ℕ) (q : FreeUltra) :
    (∀ E : Set ℕ, J.Small (· ∈ E) → ∀ U ∈ q.val, U \ E ∈ q.val) ↔
      (q.val : Filter ℕ) ≤ dual J := by
  constructor
  · intro keep U m
    have sm : J.Small (· ∈ Uᶜ) := (mem_dual J U).mp m
    simpa using keep _ sm univ (show univ ∈ q.val from Filter.univ_mem)
  exact fun le _ sm _ m => keep_filter_of_small sm le m

/-- If a point is not fixed in advance, one can choose it once for a
decreasing chain of positive obligations, before choosing any cuts. -/
theorem exists_keep_small_iff {J : SetIdeal ℕ} (hj : Admissible J)
    {D : ℕ → Set ℕ} (dec : Antitone D) :
    (∀ n, Positive J (D n)) ↔
      ∃ q : FreeUltra, q ∈ chainLocus D ∧
        ∀ E : Set ℕ, J.Small (· ∈ E) → ∀ U ∈ q.val, U \ E ∈ q.val := by
  rw [positive_chain_iff hj dec]
  exact exists_congr fun q => by rw [keep_small_iff,and_comm]

end FreeUltra
end InfinitaryCombinatorics
