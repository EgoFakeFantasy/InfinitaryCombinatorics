import InfinitaryCombinatorics.PCF.ScaleCutLadders

/-!
# Stationarily many genuine exact cuts above a singular limit
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J K : Ideal I} {A k : I → Cardinal.{u}}
  {χ τ ν : Cardinal.{u}} {s : Point τ → Section A} {z : Point τ} {g : I → Ordinal.{u}}

/-- Every preassigned scale has, stationarily often at cofinality ν,
a genuine exact bound whose moving cofinality profile tends to χ.
The profile is not asserted to be the fixed value ν. -/
theorem RowScale.stationary_cuts [Infinite I] (p : RowScale J s)
    (hr : ∀ i, (A i).IsRegular) (ht : τ.IsRegular)
    (hm : χ.IsSingular) (hi : #I < χ) (hk : ∀ ρ < χ, J.Eventually fun i => ρ < A i)
    (hv : ν.IsRegular) (hg : χ < ν) (hl : ν < τ) :
    PcfProject.Stationary {z : Point τ | Order.cof (Iio z) = ν ∧
      ∃ g, ScaleCut J s z g ∧ ∀ ρ < χ, J.Eventually fun i => ρ < (g i).cof} := by
  classical
  intro D hd
  letI := point_nonempty hv
  letI := point_nonempty ht
  letI := WellFoundedLT.toOrderBot (Point τ)
  letI := WellFoundedLT.conditionallyCompleteLinearOrderBot (Point τ)
  obtain ⟨q,hq,hD,hL⟩ := p.ladder_indices hr ht hl hd.isCofinal
  obtain ⟨b,hb⟩ := strict_bound ht ((mk_ord_toType _).trans_lt hl) q
  have hdq : BddAbove (range q) := ⟨b,forall_mem_range.mpr fun x => (hb x).le⟩
  let z := sSup (range q)
  obtain ⟨hz,hcf⟩ := sup_cofinality hv hq hdq
  have hc (y) (hy : y < z) : ∃ x, y < q x := by
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := (lt_csSup_iff hdq (range_nonempty q)).mp hy
    exact ⟨x,hx⟩
  have cut : z ∈ StrictLimitPoints D := by
    obtain ⟨x⟩ := point_nonempty hv
    refine ⟨⟨_,hz x⟩,fun y hy => ?_⟩
    obtain ⟨x,hx⟩ := hc y hy
    exact ⟨q x,hD x,hx,hz x⟩
  have inc : OrdinalProduct.Increasing J (fun x => ordinalRows s (q x)) :=
    fun _ _ h => p.ord_inc (hq h)
  obtain ⟨g,_,he,hg'⟩ := exact_of_ladders hv hm hi hg inc
    (fun ρ hρ y => J.eventually_mono (J.eventually_and (hk _ hρ) (hL ρ y))
      fun _ hh x hx => (ordinalRows_lt_iff.mpr (hh.2 hh.1 x hx)).le)
  exact ⟨z,⟨hcf,g,ScaleCut.from_cofinal p hz hc he,hg'⟩,
    strictLimitPoints_subset_of_dirSupClosed hd.dirSupClosed cut⟩

end InfinitaryCombinatorics.PCF
