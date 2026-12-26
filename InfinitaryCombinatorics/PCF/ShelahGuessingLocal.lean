import InfinitaryCombinatorics.PCF.ShelahGuessingCover
import InfinitaryCombinatorics.Principles.ShelahGuessing.Lists

/-! # The boundary length ω₁ under the Strong Hypothesis

The additional local input is explicit. There is no assumption of
singularity or countable cofinality on the predecessor in these results.
-/

namespace InfinitaryCombinatorics.PCF

open Cardinal ShelahGuessing
universe u
variable {χ : Cardinal.{u}}

theorem ShelahStrong.g_iff_pr (h : ShelahStrong.{u}) (hχ : ℵ₁ ≤ χ) :
    G χ ↔ Pr (Order.succ χ) ℵ₁ :=
  ShelahGuessing.g_iff_pr hχ (h.meeting hχ)

theorem ShelahStrong.pr_of_W (h : ShelahStrong.{u}) (hχ : ℵ₁ ≤ χ) (hw : W χ) :
    Pr (Order.succ χ) ℵ₁ :=
  hw.pr hχ (h.meeting hχ)

theorem ShelahStrong.pr_of_lists (h : ShelahStrong.{u}) (hχ : ℵ₁ ≤ χ)
    (hc : CoherentLists χ) : Pr (Order.succ χ) ℵ₁ :=
  hc.pr hχ (h.meeting hχ)

theorem ShelahStrong.pr_of_weakSquare (h : ShelahStrong.{u}) (hχ : ℵ₁ ≤ χ)
    (hs : WeakSquare χ) : Pr (Order.succ χ) ℵ₁ :=
  ShelahGuessing.pr_of_weakSquare hχ (h.meeting hχ) hs

end InfinitaryCombinatorics.PCF
