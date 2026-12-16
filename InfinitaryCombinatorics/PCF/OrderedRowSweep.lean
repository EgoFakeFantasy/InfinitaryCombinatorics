import InfinitaryCombinatorics.PCF.OrderedRowSlots

/-!
# A single diverging cap for the cuts and their cofinalities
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
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}

theorem LowCutSweep.shrink (p : LowCutSweep k i e y A)
    {M : Point δ → ℕ} (hm : HeightDiverges ((Ideal.finiteSet ℕ).pushforward e) M) :
    LowCutSweep k i e y (fun j => min (A j) (M j)) := by
  refine ⟨fun r => ((Ideal.finiteSet ℕ).pushforward e).eventually_mono
    (((Ideal.finiteSet ℕ).pushforward e).eventually_and (p.1 r) (hm r))
    (fun _ h => lt_min h.1 h.2),?_⟩
  intro K hk he g hg hl
  exact p.2 K hk he g hg (K.eventually_mono hl fun _ h => h.trans (min_le_left _ _))

theorem SimultaneousFirstBlock.screened_rows
    (w : SimultaneousFirstBlock k μ S i t a R e c b)
    (h : CutRowData k μ G C) (p : LowCutRows k i R e y)
    {P : ℕ → Point δ → Prop}
    (hp : ∀ r, ((Ideal.finiteSet ℕ).pushforward e).Eventually (P r)) :
    ∃ H, LowCutSweep k i e y H ∧
      ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => ∀ r ≤ H j, P r j := by
  obtain ⟨M,hm,hM⟩ := ladder_screen_ceiling w.increasing.injective hp
  obtain ⟨V,hV,_⟩ := w.screen.read (n := 0) (m := 1) (fun _ => rfl)
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hV.strict_limit)
  have hsing := h.continuous.singular h.strict hlim h.uncountable (h.large i)
  have hc (ρ) (hρ : ρ < k i) : ∃ m, ∀ l ≥ m, ρ < k (e l) := by
    obtain ⟨j,hj,hj'⟩ := h.continuous i hlim _ hρ
    obtain ⟨m,hm⟩ := ladder_test_tail (w.finalSeg j hj)
    exact ⟨m,fun _ hl => hj'.trans (h.strict (hm _ hl))⟩
  obtain ⟨H,hH⟩ := p.sweep h.uncountable (h.large i) hsing h.strict w.increasing
    (fun m => (w.sites m).2) hc (h.vertical i)
  exact ⟨_,hH.shrink hm,((Ideal.finiteSet ℕ).pushforward e).eventually_mono hM
    fun _ h r hr => h r (hr.trans (min_le_right _ _))⟩

end InfinitaryCombinatorics.PCF
