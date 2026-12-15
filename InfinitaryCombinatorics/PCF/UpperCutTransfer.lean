import InfinitaryCombinatorics.PCF.GeneratorCutTransfer

/-!
# Transfer by a spectral upper bound on actual initial segments

A numerical upper bound for the spectrum of the selected initial
segments suffices. Unlike a bound on a pseudopower, this tests only
the rows in use. The two estimates may use different systems.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} [LinearOrder I] [WellFoundedLT I] {a k : I → Cardinal.{u}}
  {S : Set I} {B : Cardinal.{u} → Set I} {μ : Cardinal.{u}}

/-- Transfer to all limit points of S, given an upper estimate on
the relevant initial segments. -/
theorem CofinalGeneratorBound.transfer_of_upper
    (h : CofinalGeneratorBound a k B S μ)
    (hr : ∀ j, (a j).IsRegular) (hp : ∀ j, #I < a j)
    (hB : ∀ ν, Generates a ν (B ν))
    (hm : ∀ j, k j ≤ a j) (hg : Monotone k)
    (hc : ContinuousBelow k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hl : ∀ i ∈ StrictLimitPoints S, (k i).IsSingular)
    (ha : ∀ i ∈ StrictLimitPoints S, a i < μ)
    (hb : ∀ i ∈ StrictLimitPoints S, ∀ j ∈ S, j < i → a j < k i)
    (hu : ∀ i ∈ StrictLimitPoints S, ∀ ν, OnSupport a (S ∩ Iio i) ν → ν ≤ a i) :
    ∀ τ < μ, OnSupport a (S ∪ StrictLimitPoints S) τ → τ ∈ range a := by
  have step (i) (hi : i ∈ StrictLimitPoints S) : OnSupport a S (a i) := by
    obtain ⟨ν,_,_,hw,hcof⟩ := (cofinalAt_cut hi hc hg hm (hb i hi)).generator (hl i hi) hr hp hB
    have hle := hu i hi ν hw
    rw [le_antisymm (h i hi ν (hle.trans_lt (ha i hi)) hcof) hle]
    exact hw.mono inter_subset_left
  have ht : S ∪ StrictLimitPoints S ⊆ pcfClosure a S :=
    union_subset (subset_pcfClosure hr S) (fun i hi => step i hi)
  intro ν hν hn
  have hS := (onSupport_closure hr hp).mp (hn.mono ht)
  rcases hS.first_cut hν hr hm hg hc he with ⟨i,_,hi⟩ | ⟨i,hi,_,hw,hmin⟩
  · exact ⟨i,hi⟩
  exact ⟨i,le_antisymm (h i hi ν hν
    (hw.cofinal_generator hmin hi hc hg hm (hb i hi) hr hp hB)) (hu i hi ν hw)⟩

end InfinitaryCombinatorics.PCF
