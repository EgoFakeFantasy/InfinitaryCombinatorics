import InfinitaryCombinatorics.MAD.WeightedRows
import InfinitaryCombinatorics.MAD.FiniteRowProducts

/-!
# Small products tested by positive restrictions for weighted block ideals

For a fixed weight and length sequence, the finite-row condition is
equivalent to testing the consecutive partition of ℕ. It then works
for every family of blocks with enough points, even inside a prescribed
domain. The cofinality hypothesis enters only in the choice of lengths.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Invariants Cardinal Topology Filter

/-- Every sequence in every indicated product has an ordinary convergent
restriction whose domain is J-positive and contained in Y. -/
def SmallProductsPositiveLimits (P : ∀ X : Type, TopologicalSpace X → Prop)
    (κ : Cardinal.{0}) (J : SetIdeal ℕ) (Y : Set ℕ) : Prop :=
  ∀ (ι : Type) (X : ι → Type) [t : ∀ i, TopologicalSpace (X i)],
    #ι < κ → (∀ i, P (X i) (t i)) → ∀ u : ℕ → ∀ i, X i,
    ∃ x, ConvergesInside J u Y x

/-- The length lower bounds are fixed before the domain, blocks, index
set, factors and sequence. -/
def SmallProductsWeightedBlocks (P : ∀ X : Type, TopologicalSpace X → Prop)
    (κ : Cardinal.{0}) (h l : ℕ → ℕ) : Prop :=
  ∀ (C : ℕ → Set ℕ) (Y : Set ℕ), (∀ n, (l n : ENat) ≤ (Y ∩ C n).encard) →
    SmallProductsPositiveLimits P κ (weightedWidth C h) Y

variable {P : ∀ X : Type, TopologicalSpace X → Prop} {κ : Cardinal.{0}}
    {h l : ℕ → ℕ} {J : SetIdeal ℕ} {Y : Set ℕ}

/-- An increasing sequence of actual indices, with positive range. -/
theorem SmallProductsPositiveLimits.subsequence
    (limits : SmallProductsPositiveLimits P κ J Y) (hj : Admissible J)
    (ι : Type) (X : ι → Type) [t : ∀ i, TopologicalSpace (X i)]
    (size : #ι < κ) (good : ∀ i, P (X i) (t i)) (u : ℕ → ∀ i, X i) :
    ∃ (x : ∀ i, X i) (e : ℕ → ℕ), StrictMono e ∧ range e ⊆ Y ∧
      Positive J (range e) ∧ Tendsto (u ∘ e) atTop (𝓝 x) := by
  obtain ⟨x,hx⟩ := limits ι X size good u
  exact ⟨x,(convergesInside_iff_subsequence hj).mp hx⟩

theorem SmallProductsPositiveLimits.seqCompact
    (limits : SmallProductsPositiveLimits P κ J Y) (hj : Admissible J) :
    SmallProductsSeqCompact P κ := by
  intro ι X t size good
  constructor
  intro u _
  obtain ⟨x,e,mono,_,_,lim⟩ := limits.subsequence hj ι X size good u
  exact ⟨x,mem_univ _,e,mono,lim⟩

theorem SmallProductsWideRows.weightedBlocks (rows : SmallProductsWideRows P κ h l) :
    SmallProductsWeightedBlocks P κ h l := by
  intro C Y room ι X t size good u
  exact weighted_convergence_of_rows (rows ι X size good) room u

theorem SmallProductsWeightedBlocks.consecutive (all : SmallProductsWeightedBlocks P κ h l) :
    SmallProductsPositiveLimits P κ (weightedWidth (rowBlocks l) h) univ :=
  all _ _ fun _ => by rw [univ_inter,rowBlocks_encard]

theorem SmallProductsWeightedBlocks.finite (all : SmallProductsWeightedBlocks P κ h l)
    {C : ℕ → Set ℕ} (fin : ∀ n, (C n).Finite)
    (room : ∀ n, l n ≤ (C n).ncard) :
    SmallProductsPositiveLimits P κ (weightedWidth C h) univ := by
  refine all C univ fun n => ?_
  rw [univ_inter,← (fin n).cast_ncard_eq,Nat.cast_le]
  exact room n

/-- On any admissible choice of block sizes, read the positive
restriction as an ordinary subsequence of the given product sequence. -/
theorem SmallProductsWeightedBlocks.subsequence
    (all : SmallProductsWeightedBlocks P κ h l) (pos : ∀ n, 0 < h n)
    (len : ∀ n, (n+1)^2 * h n ≤ l n) {C : ℕ → Set ℕ}
    (room : ∀ n, (l n : ENat) ≤ (Y ∩ C n).encard)
    (ι : Type) (X : ι → Type) [t : ∀ i, TopologicalSpace (X i)]
    (size : #ι < κ) (good : ∀ i, P (X i) (t i)) (u : ℕ → ∀ i, X i) :
    ∃ (x : ∀ i, X i) (e : ℕ → ℕ), StrictMono e ∧ range e ⊆ Y ∧
      Positive (weightedWidth C h) (range e) ∧ Tendsto (u ∘ e) atTop (𝓝 x) := by
  have ad : Admissible (weightedWidth C h) := weightedWidth.admissible_of_growth pos
    fun n => (Nat.cast_le.mpr (len n)).trans
      ((room n).trans (encard_le_encard inter_subset_right))
  exact (all C Y room).subsequence ad ι X size good u

theorem small_products_finiteRows_iff_consecutive
    (pos : ∀ n, 0 < h n) (len : ∀ n, 0 < l n) :
    SmallProductsFiniteRows P κ h l ↔
      SmallProductsPositiveLimits P κ (weightedWidth (rowBlocks l) h) univ := by
  refine ⟨fun rows => rows.wide.weightedBlocks.consecutive,?_⟩
  intro limits
  have wide : SmallProductsWideRows P κ h l := by
    intro ι X t size good
    exact (wideRows_iff_weighted_rowBlocks pos len).mpr (limits ι X size good)
  exact wide.finite len

theorem small_products_finiteRows_iff_weighted_blocks
    (pos : ∀ n, 0 < h n) (len : ∀ n, 0 < l n) :
    SmallProductsFiniteRows P κ h l ↔ SmallProductsWeightedBlocks P κ h l :=
  ⟨fun rows => rows.wide.weightedBlocks,
    fun all => (small_products_finiteRows_iff_consecutive pos len).mpr all.consecutive⟩

theorem small_products_seqCompact_iff_weighted_blocks (gap : boundingNumber < κ.ord.cof) :
    SmallProductsSeqCompact P κ ↔
      ∀ h : ℕ → ℕ, (∀ n, 0 < h n) → ∃ l : ℕ → ℕ, (∀ n, (n+1)^2 * h n ≤ l n) ∧
        SmallProductsWeightedBlocks P κ h l := by
  rw [small_products_seqCompact_iff_finite gap]
  exact forall_congr' fun _ => forall_congr' fun pos => exists_congr fun _ =>
    and_congr_right fun len =>
      small_products_finiteRows_iff_weighted_blocks pos (positive_row_lengths pos len)

/-- One partition into consecutive intervals per positive weight suffices.
Its intervals have lengths l n and cover ℕ without overlap. -/
theorem small_products_seqCompact_iff_consecutive (gap : boundingNumber < κ.ord.cof) :
    SmallProductsSeqCompact P κ ↔
      ∀ h : ℕ → ℕ, (∀ n, 0 < h n) → ∃ l : ℕ → ℕ, (∀ n, (n+1)^2 * h n ≤ l n) ∧
        SmallProductsPositiveLimits P κ (weightedWidth (rowBlocks l) h) univ := by
  rw [small_products_seqCompact_iff_finite gap]
  exact forall_congr' fun _ => forall_congr' fun pos => exists_congr fun _ =>
    and_congr_right fun len =>
      small_products_finiteRows_iff_consecutive pos (positive_row_lengths pos len)

/-- The actual blocks can be any pairwise disjoint finite sets of at
least the prescribed lengths. The same l works for all such systems. -/
theorem small_products_seqCompact_iff_disjoint_blocks (gap : boundingNumber < κ.ord.cof) :
    SmallProductsSeqCompact P κ ↔
      ∀ h : ℕ → ℕ, (∀ n, 0 < h n) → ∃ l : ℕ → ℕ, (∀ n, (n+1)^2 * h n ≤ l n) ∧
        ∀ C : ℕ → Set ℕ, (∀ n, (C n).Finite) →
          Pairwise (fun i j => Disjoint (C i) (C j)) → (∀ n, l n ≤ (C n).ncard) →
          SmallProductsPositiveLimits P κ (weightedWidth C h) univ := by
  constructor
  · intro prod h pos
    obtain ⟨l,len,all⟩ := (small_products_seqCompact_iff_weighted_blocks gap).mp prod h pos
    exact ⟨l,len,fun _ fin _ room => all.finite fin room⟩
  intro test
  apply (small_products_seqCompact_iff_consecutive gap).mpr
  intro h pos
  obtain ⟨l,len,limits⟩ := test h pos
  exact ⟨l,len,limits _ (rowBlocks_finite l)
    (rowBlocks_disjoint (positive_row_lengths pos len)) (fun n => (rowBlocks_ncard l n).ge)⟩

/-- A single tall Fσ ideal can serve every product in the class.
The reverse implication only uses admissibility. -/
theorem small_products_seqCompact_iff_tall_fsigma (gap : boundingNumber < κ.ord.cof) :
    SmallProductsSeqCompact P κ ↔
      ∃ J : SetIdeal ℕ, Admissible J ∧ Tall J ∧ FSigma J ∧ SmallProductsPositiveLimits P κ J univ := by
  constructor
  · intro prod
    obtain ⟨l,len,limits⟩ := (small_products_seqCompact_iff_consecutive gap).mp prod
      (fun _ => 1) (fun _ => Nat.zero_lt_one)
    obtain ⟨ad,tall,fs⟩ := weighted_rowBlocks_ideal (h := fun _ => 1)
      (fun _ => Nat.zero_lt_one) len
    exact ⟨_,ad,tall,fs,limits⟩
  rintro ⟨_,ad,_,_,limits⟩
  exact limits.seqCompact ad

end InfinitaryCombinatorics.MADTheory
