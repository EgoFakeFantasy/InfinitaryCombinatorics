import InfinitaryCombinatorics.PCF.ForwardLift

/-!
# An original-law or later-support dichotomy

For a least illegal terminal value, obtained at a true cut, we
retain the law on its own large set whenever possible. Otherwise
there is an exact scale for that same value on a later interval
of actual lower labels, all read cofinally on the original cut.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem CutLaw.terminal_forward (h : CutLaw C i U)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C)
    (hb : ∃ t, τ < k t)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0))
    (hl : ∀ ρ < τ, OnSupport (horizontalRow k 0) C ρ → ρ ∈ range (horizontalRow k 0)) :
    (∃ Y ⊆ C, U.Eventually Y ∧ StableTerminal k Y i τ) ∨
    (∃ X ⊆ C ∩ Iio i, U.Eventually X ∧ ∃ q Y, ForwardRealization k X i q τ Y) := by
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := ((mk_ord_toType δ).trans_lt (hk j)).trans (base_lt_horizontalRow k 0 j)
  obtain ⟨B,X,hX⟩ := h.kernel (fun j => rowArray_regular h0 (j,0)) hp ht hn hl
  let T := tailImage (horizontalRow k 0) X i
  by_cases hT : OnSupport (horizontalRow k 0) (T ∩ Ici i) τ
  · obtain ⟨t,ht'⟩ := hb
    obtain ⟨q,hq,hr⟩ := hT.rightmost hn hX.regular
      ⟨t,fun j hj => (ht'.trans_le (hg.monotone hj)).trans (base_lt_horizontalRow k 0 j)⟩
    have ha := isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ T) (hr.unbounded hX.regular hq))
    have hs := hc.singular hg ha hu (hk q)
    obtain ⟨Y,hY,hv⟩ := hX.advance hc hg ha hs hq hr
    right
    refine ⟨X,hX.inside,hX.large,q,Y,hq,hs,hv,hY.trans inter_subset_right,
      fun j hj => ⟨hX.strict (hY hj).1,(hY hj).1⟩,?_,hr.inactive⟩
    intro ρ he
    have hh := (he.mono (hY.trans inter_subset_left)).tailImage_lift hX.regular hX.prog
    exact ⟨(hX.status hh).1,hh,(hX.status hh).2⟩
  have ha := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx)
  obtain ⟨Y,hY,he,hs⟩ := hX.isolate hc hg ha (hc.singular hg ha hu (hk i)) hx.1 hT
  exact Or.inl ⟨Y,hY.trans (hX.inside.trans inter_subset_left),he,hs⟩


end InfinitaryCombinatorics.PCF
