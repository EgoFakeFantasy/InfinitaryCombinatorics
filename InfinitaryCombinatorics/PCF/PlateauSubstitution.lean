import InfinitaryCombinatorics.PCF.PlateauComparison

/-!
# An undershooting law concentrates on pointwise overshoots

If many sites admitted a realizing inner law, their Fubini sum
along the original law would realize the same low value on the
fixed plateau. Principal padding off the large set does not change
the input factors.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

theorem TracePlateau.overshoot (h : TracePlateau k μ B E d)
    (hm : μ.IsSingular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hB : JechSystem (rowArray k) B) (hi : Order.IsSuccLimit i)
    (hs : ∀ j ∈ C, Order.IsSuccLimit j)
    (hU : CutLaw C i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hl : τ < horizontalRow k 0 i) : U.Eventually (AboveTrace k E) := by
  have h0 (j) := (hu.trans (hk j)).le
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular h0 (j,0)
  have hp (j) := (mk_ord_toType δ).trans_lt ((hk j).trans (base_lt_horizontalRow k 0 j))
  let S (j) := j ∈ C ∧ ¬ AboveTrace k E j
  have hchoose (j) : ∃ V : Ideal (Point δ), V.IsUltrafilterDual ∧
      HasTrueCofinality (frame (horizontalRow k 0) V) (length (horizontalRow k 0 j)) ∧
      (S j → CutLaw E j V) := by
    by_cases hj : S j
    · have hx := hj.2
      unfold AboveTrace at hx
      push Not at hx
      obtain ⟨V,ht',ν,hν,hlo⟩ := hx
      have he := le_antisymm hlo (h.lower hm hu hk hb hg hc hB (hs j hj.1) ht' hν)
      exact ⟨V,ht'.ultra,he ▸ hν,fun _ => ht'⟩
    exact ⟨Ideal.excludePoint j,Ideal.excludePoint_isUltrafilterDual _,principal_tcf _ hr j,
      fun h' => (hj h').elim⟩
  choose V hV ht' hx using hchoose
  apply (hU.ultra.eventually_or_eventually_not _).resolve_right
  intro hn
  have hS := U.eventually_and hU.sites hn
  have hsum : CutLaw E i (U.fubini V) := by
    refine ⟨hU.ultra.fubini V hV,U.eventually_mono hS ?_,fun t ht0 =>
      U.eventually_mono (U.eventually_and hS (hU.finalSeg _ ht0)) ?_⟩
    · exact fun j hj => (V j).eventually_mono (hx j ⟨hj.1.1,hj.2⟩).sites
        fun _ hy => ⟨hy.1,mem_Iio.mpr ((mem_Iio.mp hy.2).trans (mem_Iio.mp hj.1.2))⟩
    exact fun j hj => (hx j ⟨hj.1.1.1,hj.1.2⟩).finalSeg t hj.2
  exact hl.not_ge (h.lower hm hu hk hb hg hc hB hi hsum (fubini_tcf hr hp V hV ht' hU.ultra ht))

end InfinitaryCombinatorics.PCF
