import InfinitaryCombinatorics.PCF.MarkedTerrace

/-!
# Lower test on a cofinal plateau

Use a further refinement only to get another actual law on the
earlier club. Its ultrafilter need not equal the original one.
No step identifies the generator systems of two refinements.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

theorem TracePlateau.at_limit (h : TracePlateau k μ B E d)
    (hm : μ.IsSingular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hb : ∀ j, k j < μ) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hB : JechSystem (rowArray k) B)
    (hi : Order.IsSuccLimit i) (hx : i ∈ StrictLimitPoints E) :
    ∃ V, CutLaw E i V ∧ ∃ ρ ≥ horizontalRow k 0 i,
      HasTrueCofinality (frame (horizontalRow k 0) V) (length ρ) := by
  have hx' : i ∈ StrictLimitPoints (E ∩ Iio i) := by
    refine ⟨hx.1,fun t ht => ?_⟩
    obtain ⟨j,hj,hjt,hji⟩ := hx.2 t ht
    exact ⟨j,⟨hj,hji⟩,hjt,hji⟩
  obtain ⟨V,hv,hl⟩ := exists_ultrafilterDual_ideal_extending _ (strict_cut_proper hx')
  obtain ⟨hcut,_⟩ := cutWindow.law (C := E) hv hl (fun _ hj => hj)
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular (fun t => (hu.trans (hk t)).le) (j,0)) hv
  exact ⟨V,hcut,ν,h.lower hm hu hk hb hg hc hB hi hcut ht,ht⟩

theorem CutLaw.on_prefix (h : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    OnSupport (horizontalRow k 0) (E ∩ Iio i) τ :=
  ⟨U,h.ultra,fun hn => (h.ultra.small_iff_not_eventually _).mp hn h.sites,ht⟩

theorem TailJumpSystem.realized (h : TailJumpSystem k E i d) :
    ∃ V, CutLaw E i V ∧ ∃ ρ > omegaStep (omegaStep (k i)),
      HasTrueCofinality (frame (horizontalRow k 0) V) (length ρ) := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨V,hv,he⟩ := exists_ultrafilterDual_ideal_extending _ ha.proper
  exact ⟨V,hA V hv he⟩


end InfinitaryCombinatorics.PCF
