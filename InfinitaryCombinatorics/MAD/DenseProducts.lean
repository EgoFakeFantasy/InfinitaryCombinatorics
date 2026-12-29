import InfinitaryCombinatorics.Invariants.Groupwise
import InfinitaryCombinatorics.MAD.SimultaneousProducts

/-!
# Simultaneous subsequences below the distributivity number

For a fixed sequence the infinite sets along which it converges form
a dense open family modulo finite. A common refinement works even
when the spaces have no separation axioms. In a cover by subproducts
one may choose the limit of each coordinate from any piece containing it.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Filter Topology Invariants

/-- Infinite sets on which the given sequence converges to some point. -/
def convergentIndexSets {X : Type} [TopologicalSpace X] (u : ℕ → X) : Set (Set ℕ) :=
  {s | s.Infinite ∧ ∃ x, ∀ V ∈ 𝓝 x, AlmostSubset s (u ⁻¹' V)}

theorem denseOpen_convergentIndexSets {X : Type} [TopologicalSpace X] [SeqCompactSpace X]
    (u : ℕ → X) : DenseOpen (convergentIndexSets u) := by
  refine ⟨fun _ h => h.1,?_,?_⟩
  · rintro s ⟨_,x,lim⟩ t ht le
    exact ⟨ht,x,fun V hv => le.trans (lim V hv)⟩
  intro s hs
  obtain ⟨e,he,sub,_⟩ := thin_gaps hs id
  obtain ⟨x,g,hg,lim⟩ := SeqCompactSpace.tendsto_subseq (u ∘ e)
  refine ⟨range (e ∘ g),⟨infinite_range_of_injective (he.comp hg).injective,x,?_⟩,
    range_subset_iff.mpr (fun n => sub (mem_range_self (g n)))⟩
  intro V hv
  obtain ⟨N,hN⟩ := mem_atTop_sets.mp (tendsto_def.mp lim V hv)
  apply ((finite_Iio N).image (e ∘ g)).subset
  rintro _ ⟨⟨n,rfl⟩,miss⟩
  exact ⟨n,lt_of_not_ge (fun le => miss (hN n le)),rfl⟩

/-- Refine a prescribed infinite set of indices simultaneously in fewer
than 𝔥 sequentially compact spaces. -/
theorem simultaneous_subseq_of_lt_distributivity {B : Type} (small : #B < distributivityNumber)
    (X : B → Type) [∀ b, TopologicalSpace (X b)] (comp : ∀ b, SeqCompactSpace (X b))
    (v : ∀ b, ℕ → X b) {s : Set ℕ} (hs : s.Infinite) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ range e ⊆ s ∧
      ∀ b, ∃ x : X b, Tendsto (v b ∘ e) atTop (𝓝 x) := by
  let D (b : B) := convergentIndexSets (v b)
  have dense (b : B) : DenseOpen (D b) := by
    let : SeqCompactSpace (X b) := comp b
    exact denseOpen_convergentIndexSets (v b)
  obtain ⟨y,hy,sub,mem⟩ := (distributes_iff _).mpr (le_refl distributivityNumber)
    (range D) (mk_range_le.trans_lt small) (forall_mem_range.mpr dense) s hs
  obtain ⟨e,he,inc,_⟩ := thin_gaps hy id
  refine ⟨e,he,inc.trans sub,fun b => ?_⟩
  have hb : y ∈ convergentIndexSets (v b) := mem _ (mem_range_self b)
  obtain ⟨x,lim⟩ := hb.2
  refine ⟨x,tendsto_def.mpr ?_⟩
  intro V hv
  obtain ⟨m,hm⟩ := (lim V hv).bddAbove
  apply (he.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
  intro n hn
  exact of_not_not fun miss => hn.not_ge (hm ⟨inc (mem_range_self n),miss⟩)

/-- The product theorem for the class of all sequentially compact spaces. -/
theorem smallProductsSeqCompact_distributivityNumber :
    SmallProductsSeqCompact (fun X t => @SeqCompactSpace X t) distributivityNumber := by
  intro ι X t small comp
  constructor
  intro u _
  obtain ⟨e,he,_,lim⟩ := simultaneous_subseq_of_lt_distributivity small X comp
    (fun i n => u n i) infinite_univ
  choose x conv using lim
  exact ⟨x,mem_univ _,e,he,tendsto_pi_nhds.mpr conv⟩

/-- The pieces may overlap and their index sets need not have a common
cardinality bound. Only the number of pieces is restricted. -/
theorem seqCompactSpace_of_small_cover {ι B : Type} (X : ι → Type)
    [∀ i, TopologicalSpace (X i)] (D : B → Set ι) (small : #B < distributivityNumber)
    (cover : ∀ i, ∃ b, i ∈ D b)
    (piece : ∀ b, SeqCompactSpace (∀ j : D b, X j.val)) :
    SeqCompactSpace (∀ i, X i) := by
  constructor
  intro u _
  let v (b : B) (n : ℕ) (j : D b) := u n j.val
  obtain ⟨e,he,_,lim⟩ := simultaneous_subseq_of_lt_distributivity small
    (fun b => ∀ j : D b, X j.val) piece v infinite_univ
  have each (i : ι) : ∃ x : X i, Tendsto (fun n => u (e n) i) atTop (𝓝 x) := by
    obtain ⟨b,hi⟩ := cover i
    obtain ⟨x,hx⟩ := lim b
    exact ⟨x ⟨i,hi⟩,tendsto_pi_nhds.mp hx ⟨i,hi⟩⟩
  choose x conv using each
  exact ⟨x,mem_univ _,e,he,tendsto_pi_nhds.mpr conv⟩

end InfinitaryCombinatorics.MADTheory
