import InfinitaryCombinatorics.PCF.CofinalGenerators
import InfinitaryCombinatorics.PCF.FirstSupportCut

/-!
# From lower bounds on cofinal generators to a global range condition

A non-coordinate possible cofinality has a first supporting cut.
Its generator reaches that cut cofinally. If every such generator
has at least the cut's target label and the local pseudopower does
not exceed that label, it must be precisely that target. This also
places all limit-point labels in the closure of the original set.

The argument isolates a sufficient hypothesis for the transfer
problem of Gitik–Schindler–Shelah, Sh:805, Theorem 2.7.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} [LinearOrder I] {a k : I → Cardinal.{u}}
  {S : Set I} {B : Cardinal.{u} → Set I} {μ τ : Cardinal.{u}} {i : I}

/-- At a limit cut the factors approach the lower endpoint even
when the labels are not pointwise continuous. -/
theorem cofinalAt_cut (hi : i ∈ StrictLimitPoints S) (hc : ContinuousBelow k)
    (hg : Monotone k) (hm : ∀ j, k j ≤ a j)
    (hb : ∀ j ∈ S, j < i → a j < k i) :
    CofinalAt a (S ∩ Iio i) (k i) := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hi)
  intro ξ hξ
  obtain ⟨j,hj,hk⟩ := hc _ hl _ hξ
  obtain ⟨y,hy,hjy,hyi⟩ := hi.2 j hj
  exact ⟨y,⟨hy,hyi⟩,hk.trans_le ((hg hjy.le).trans (hm _)),hb _ hy hyi⟩

/-- No assumption on the pseudopower is needed for cofinality
of the generator at the first supporting cut. -/
theorem OnSupport.cofinal_generator (h : OnSupport a (S ∩ Iio i) τ)
    (hmin : ∀ j < i, ¬ OnSupport a (S ∩ Iic j) τ)
    (hi : i ∈ StrictLimitPoints S) (hc : ContinuousBelow k)
    (hg : Monotone k) (hm : ∀ j, k j ≤ a j)
    (hb : ∀ j ∈ S, j < i → a j < k i)
    (hr : ∀ j, (a j).IsRegular) (hp : ∀ j, #I < a j)
    (hB : ∀ ν, Generates a ν (B ν)) :
    CofinalAt a ((S ∩ Iio i) ∩ B τ) (k i) := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hi)
  intro ξ hξ
  obtain ⟨j,hj,hk⟩ := hc _ hl _ hξ
  obtain ⟨U,hU,hs,ht⟩ := h
  have he : U.Eventually (· ∈ (B τ)) := (hU.small_or_compl_small _).resolve_left
    (ultra_generator hr hp (hB τ) hU ht)
  have hs' : U.Small (· ∈ (S ∩ Iic j : Set I)) := by
    by_contra hn
    exact hmin j hj ⟨U,hU,hn,ht⟩
  by_contra hn
  apply hs
  apply U.subset_small (U.union_small hs' he)
  intro y hy
  by_cases hle : y ≤ j
  · exact Or.inl ⟨hy.1,hle⟩
  exact Or.inr (fun h' => hn ⟨y,⟨hy,h'⟩,
    hk.trans_le ((hg (le_of_not_ge hle)).trans (hm _)),hb _ hy.1 hy.2⟩)

/-- At each cut, only the cofinally reached generators *below μ*
need a lower bound. -/
def CofinalGeneratorBound (a k : I → Cardinal.{u}) (B : Cardinal.{u} → Set I)
    (S : Set I) (μ : Cardinal.{u}) : Prop :=
  ∀ i ∈ StrictLimitPoints S, ∀ ν < μ,
    CofinalAt a ((S ∩ Iio i) ∩ B ν) (k i) → a i ≤ ν

/-- The input on pp is explicit and needed only at limit points
of S. The conclusion applies to all subsets of S plus its limit
points, not just to a single closed subset. -/
theorem CofinalGeneratorBound.transfer [WellFoundedLT I]
    (h : CofinalGeneratorBound a k B S μ)
    (hr : ∀ j, (a j).IsRegular) (hp : ∀ j, #I < a j)
    (hB : ∀ ν, Generates a ν (B ν))
    (hm : ∀ j, k j ≤ a j) (hg : Monotone k)
    (hc : ContinuousBelow k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hl : ∀ i ∈ StrictLimitPoints S, (k i).IsSingular)
    (ha : ∀ i ∈ StrictLimitPoints S, a i < μ)
    (hb : ∀ i ∈ StrictLimitPoints S, ∀ j ∈ S, j < i → a j < k i)
    (hu : ∀ i ∈ StrictLimitPoints S, pseudopower (k i) ≤ a i) :
    ∀ τ < μ, OnSupport a (S ∪ StrictLimitPoints S) τ → τ ∈ range a := by
  have step (i) (hi : i ∈ StrictLimitPoints S) :=
    (cofinalAt_cut hi hc hg hm (hb i hi)).pin (hl i hi) hr hp hB (hu i hi)
      (fun ν _ hν hn => h i hi ν (hν.trans_lt ((hu i hi).trans_lt (ha i hi))) hn)
  have ht : S ∪ StrictLimitPoints S ⊆ pcfClosure a S :=
    union_subset (subset_pcfClosure hr S) (fun i hi => (step i hi).1.mono inter_subset_left)
  intro ν hν hn
  have hS := (onSupport_closure hr hp).mp (hn.mono ht)
  rcases hS.first_cut hν hr hm hg hc he with ⟨i,_,hi⟩ | ⟨i,hi,_,hw,hmin⟩
  · exact ⟨i,hi⟩
  refine ⟨i,le_antisymm
    (h i hi ν hν (hw.cofinal_generator hmin hi hc hg hm (hb i hi) hr hp hB)) ?_⟩
  obtain ⟨ξ,hξ,hcut⟩ := (step i hi).2
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hi)
  obtain ⟨j,hj,hk⟩ := hc _ hlim _ hξ
  rcases hw.split (Iic j) with hj'|hj'
  · exact (hmin j hj (hj'.mono fun _ hx => ⟨hx.1.1,hx.2⟩)).elim
  apply Order.lt_succ_iff.mp
  apply (below_iff_onSupport hr).mp (hB (a i)).small
  apply hj'.mono
  intro y hy
  exact hcut y hy.1 (hk.trans_le ((hg (le_of_not_ge hy.2)).trans (hm _)))
    (hb i hi y hy.1.1 hy.1.2)

end InfinitaryCombinatorics.PCF
