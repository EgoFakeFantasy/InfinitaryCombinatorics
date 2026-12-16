import InfinitaryCombinatorics.PCF.SlopeSite

/-!
# Cofinal actual spectra on every unthinned graph tail
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

/-- Every proposed threshold still admits escaping laws reading cofinally
many values strictly below the cut. The graph is over the original ladder
and the law extends its original cofinite image. -/
def SlopeLeak (k : Point δ → Cardinal.{u}) (e : ℕ → Point δ) (a : ℕ)
    (r : Point δ → ℕ → Point δ × ℕ) (χ : Cardinal.{u}) : Prop :=
  ∀ D : ℕ → ℕ, ∀ ξ < χ, ∃ (η : Cardinal.{u}) (V : Ideal (Point δ)) (g : Point δ → ℕ),
    ξ < η ∧ η < χ ∧ V.IsUltrafilterDual ∧ ((Ideal.finiteSet ℕ).pushforward e).Le V ∧
    (V.Eventually fun j => D (Function.invFun e j) ≤ g j) ∧
    (gapRectangle e a univ univ).Le (heightLaw V r g) ∧
    HasTrueCofinality (frame (rowArray k) (heightLaw V r g)) (length η)

theorem SlopeSite.leak (hs : SlopeSite e a r) (hi : Function.Injective e)
    {b : (Point δ → ℕ) → Cardinal.{u}} {V : (Point δ → ℕ) → Ideal (Point δ)}
    {f : (Point δ → ℕ) → Point δ → ℕ}
    (h : SlabAscent (rowArray k) r ((Ideal.finiteSet ℕ).pushforward e) G τ b V f)
    {θ : Cardinal.{u}} {v : Point θ → Point δ → ℕ}
    (hh : Factors (b ∘ v) χ) (hc : ∀ d, ∃ x, b d < b (v x)) :
    SlopeLeak k e a r χ := by
  intro F ξ hξ
  obtain ⟨x,hx⟩ := hh.tend ξ hξ
  let d (j : Point δ) := max (v x j) (max (Function.invFun e j) (F (Function.invFun e j)))
  obtain ⟨y,hy⟩ := hc d
  have hd : b (v x) ≤ b d :=
    h.monotone (((Ideal.finiteSet ℕ).pushforward e).eventually_of_forall fun _ => le_max_left _ _)
  have he : (V d).Eventually fun j =>
      max (Function.invFun e j) (F (Function.invFun e j)) ≤ f d j :=
    (V d).eventually_mono (h.high d) fun _ hj => (le_max_right _ _).trans hj
  exact ⟨b d,V d,f d,(hx x le_rfl).trans_le hd,hy.trans (hh.below y),h.ultra d,h.extendsSite d,
    (V d).eventually_mono he fun _ hj => le_of_max_le_right hj,
    hs.rectangle hi (h.extendsSite d)
      ((V d).eventually_mono he fun _ hj => le_of_max_le_left hj),h.realises d⟩

theorem SlopeLeak.above (hz : SlopeLeak k e a r χ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) (hc : ℵ₀ < χ.ord.cof) :
    k i < χ := by
  have hp : 0 < χ := by
    by_contra! hn
    rw [nonpos_iff_eq_zero.mp hn,ord_zero,Ordinal.cof_zero] at hc
    exact hc.not_ge bot_le
  obtain ⟨_,_,_,_,hl,hu,_,_,he,ht⟩ := hz (fun n => n) 0 hp
  exact (p.escaping h (hu.pushforward _) he ht).trans hl

end InfinitaryCombinatorics.PCF
