import InfinitaryCombinatorics.PCF.LowCutRead

/-!
# Diagonal realization of the source terminal on an earlier scale
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {A : Point δ × ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {H g : Point δ → ℕ}

theorem LowCutSweep.on_ladder (p : LowCutSweep k i e v H) :
    HasTrueCofinality (frame (fun j => v (H j) j) ((Ideal.finiteSet ℕ).pushforward e))
      (length (horizontalRow k 0 i)) :=
  (p.2 _ (Ideal.finiteSet_isProper.pushforward _) (fun _ h => h) H p.1
    (((Ideal.finiteSet ℕ).pushforward e).eventually_of_forall fun _ => le_rfl)).2

/-- For any preassigned scale of any late row from the stationary
first-block theorem, take actual proper cuts. Then the source
terminal is a diagonal of their low cofinalities, with all slow
escapes working uniformly over every proper extension. -/
theorem SimultaneousFirstBlock.low_diagonal
    (w : SimultaneousFirstBlock k μ S i t a R e c b)
    (h : CutRowData k μ G C) (n : ℕ)
    {s : Point (c (n+1)) → Section (fun j => finStep (k j) (a+n+1))}
    (p : RowScale ((Ideal.finiteSet ℕ).pushforward e) s) :
    ∃ v H, LowCutRows k i R e v ∧ LowCutSweep k i e v H ∧
      ∀ r, ∃ z g, Order.cof (Iio z) = finStep (k i) (R+r+1) ∧
      ScaleCut ((Ideal.finiteSet ℕ).pushforward e) s z g ∧ v r = fun j => (g j).cof := by
  obtain ⟨v,hv,hcut⟩ := w.on_scale n p
  obtain ⟨V,hV,_⟩ := w.screen.read (n := 0) (m := 1) (fun _ => rfl)
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hV.strict_limit)
  have hsing := h.continuous.singular h.strict hlim h.uncountable (h.large i)
  have hc (ρ) (hρ : ρ < k i) : ∃ m, ∀ l ≥ m, ρ < k (e l) := by
    obtain ⟨j,hj,hj'⟩ := h.continuous i hlim _ hρ
    obtain ⟨m,hm⟩ := ladder_test_tail (w.finalSeg j hj)
    exact ⟨m,fun _ hl => hj'.trans (h.strict (hm _ hl))⟩
  obtain ⟨H,hH⟩ := hv.sweep h.uncountable (h.large i) hsing h.strict w.increasing
    (fun m => (w.sites m).2) hc (h.vertical i)
  exact ⟨v,H,hv,hH,hcut⟩

end InfinitaryCombinatorics.PCF
