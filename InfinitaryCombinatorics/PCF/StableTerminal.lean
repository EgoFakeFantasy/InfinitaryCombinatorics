import InfinitaryCombinatorics.PCF.RightmostCut

/-!
# A true terminal scale on a cofinal support below a specified cut

The underlying sites are unchanged. In particular the scale is for
the entire bounded ideal on that support, not just an ultrafilter.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

def StableTerminal (k : Point δ → Cardinal.{u}) (Y : Set (Point δ))
    (q : Point δ) (τ : Cardinal.{u}) : Prop :=
  Y ⊆ Iio q ∧ q ∈ StrictLimitPoints Y ∧ ∃ hq : ∃ t, t < q,
    (cutWindow Y q hq).IsProper ∧
    HasTrueCofinality (frame (horizontalRow k 0) (cutWindow Y q hq)) (length τ) ∧
    ∀ V : Ideal (Point δ), V.IsUltrafilterDual → (cutWindow Y q hq).Le V →
      HasTrueCofinality (frame (horizontalRow k 0) V) (length τ)

theorem strict_cut_proper (h : q ∈ StrictLimitPoints Y) :
    (cutWindow Y q h.1).IsProper := by
  rintro ⟨t,ht,hh⟩
  obtain ⟨j,hj,hjt,_⟩ := h.2 t ht
  exact hh _ hj hjt trivial

theorem StableTerminal.make (hr : ∀ j, (horizontalRow k 0 j).IsRegular)
    (hp : ∀ j, #(Point δ) < horizontalRow k 0 j)
    (hs : Y ⊆ Iio q) (h : q ∈ StrictLimitPoints Y)
    (ht : ∀ V, CutLaw Y q V →
      HasTrueCofinality (frame (horizontalRow k 0) V) (length τ)) :
    StableTerminal k Y q τ := by
  have hp' := strict_cut_proper h
  have hv (V : Ideal (Point δ)) (hu : V.IsUltrafilterDual)
      (hl : (cutWindow Y q h.1).Le V) :=
    ht V (cutWindow.law hu hl (show Y ⊆ Y ∩ Iio q from fun _ hy => ⟨hy,hs hy⟩)).1
  exact ⟨hs,h,h.1,hp',tcf_of_all_extensions hr hp hp' hv,hv⟩

theorem CutLaw.accumulates (h : CutLaw C i U)
    (hi : ∃ j, j < i) (he : U.Eventually Y) :
    i ∈ StrictLimitPoints Y := by
  refine ⟨hi,?_⟩
  intro t ht
  by_contra hn
  apply h.ultra.1.not_eventually_false
  exact U.eventually_mono (U.eventually_and (U.eventually_and he h.sites)
    (h.finalSeg t ht)) fun j hj => hn ⟨j,hj.1.1,hj.2,hj.1.2.2⟩


end InfinitaryCombinatorics.PCF
