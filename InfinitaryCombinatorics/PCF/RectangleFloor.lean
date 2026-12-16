import InfinitaryCombinatorics.PCF.SlopeTransfer
import InfinitaryCombinatorics.PCF.RectangularTransfer

/-!
# The least reading of the rectangle over any prescribed station ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

def rectangleValues (k : Point δ → Cardinal.{u}) (K : Ideal (Point δ)) : Set Cardinal.{u} :=
  {ξ | ∃ W : Ideal (Point δ × ℕ), W.IsUltrafilterDual ∧ (rowRectangle K).Le W ∧
    HasTrueCofinality (frame (rowArray k) W) (length ξ)}

structure RectangleFloor (k : Point δ → Cardinal.{u}) (K : Ideal (Point δ))
    (ρ τ : Cardinal.{u}) : Prop where
  proper : K.IsProper
  minimum : IsLeast (rectangleValues k K) ρ
  upper : ∀ ξ ∈ rectangleValues k K, ξ ≤ τ

theorem rowRectangle.extends_ladder (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (a : ℕ) :
    (gapRectangle e a univ univ).Le (rowRectangle K) := by
  rintro T ⟨b,hb⟩
  refine ⟨a+b,he _ (slope_tail ⟨b,fun x hx m hm => ?_⟩)⟩
  have ht := hb x (mem_univ _) hx (m-(a+1)) (mem_univ _) (by omega)
  rwa [show a+(m-(a+1))+1 = m by omega] at ht

theorem FirstGapLadder.rectangle_floor (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hs : TracePlateau k μ G S d) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    ∃ ρ, k i < ρ ∧ RectangleFloor k K ρ (c 0) := by
  obtain ⟨V,hv,hv'⟩ := exists_ultrafilterDual_ideal_extending _ (rowRectangle.proper hk)
  obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed (rowArray_regular h.aleph) hv
  obtain ⟨η,hη,hmin⟩ := Cardinal.lt_wf.has_min (rectangleValues k K) ⟨ξ,V,hv,hv',ht⟩
  have hg := rowRectangle.extends_ladder he a
  refine ⟨η,?_,hk,⟨hη,fun x hx => le_of_not_gt (hmin x hx)⟩,?_⟩
  · obtain ⟨W,hw,hl,ht'⟩ := hη
    exact p.escaping h hw (Ideal.le_trans hg hl) ht'
  rintro ζ ⟨W,hw,hl,hζ⟩
  exact h.system.tcf_le_of_mem hw hζ (hl _ (hg _ (p.upper_screen h hs univ univ)))

theorem RectangleFloor.full (q : RectangleFloor k K ρ τ)
    (h : CutRowData k μ G C) (he : ρ = τ) :
    HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length τ) := by
  have hr := rowArray_regular h.aleph
  apply tcf_of_all_extensions hr (rowArray_progressive h.aleph h.size)
    (rowRectangle.proper q.proper)
  intro W hw hl
  obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed hr hw
  have hx : ξ ∈ rectangleValues k K := ⟨W,hw,hl,ht⟩
  exact le_antisymm (q.upper _ hx) (he ▸ q.minimum.2 hx) ▸ ht

end InfinitaryCombinatorics.PCF
