import InfinitaryCombinatorics.PCF.ThresholdArrival

/-!
# The strict limit of the actual rows along a prescribed free height law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- The limiting cardinal belongs to this law, not a further
subsequence selected independently of it. -/
structure DirectedHeightCut (c : ℕ → Cardinal.{u}) (L : Ideal (ULift.{u} ℕ))
    (χ : Cardinal.{u}) : Prop where
  below : L.Eventually fun n => c (n.down+1) < χ
  above : ∀ ξ < χ, L.Eventually fun n => ξ < c (n.down+1)

theorem FirstGapLadder.directed_cut (p : FirstGapLadder k μ S i t a e c)
    (hl : FreeHeights L) (hb : L.Eventually fun n => c (n.down+1) < μ) :
    ∃ χ ≤ μ, DirectedHeightCut c L χ := by
  let A := {ξ | L.Eventually fun n => c (n.down+1) < ξ}
  obtain ⟨χ,hχ,hmin⟩ := Cardinal.lt_wf.has_min A ⟨μ,hb⟩
  have hm : χ ≤ μ := le_of_not_gt (hmin μ hb)
  refine ⟨χ,hm,hχ,fun ξ hξ => ?_⟩
  have hne : L.Eventually fun n => ¬ c (n.down+1) < ξ :=
    (hl.ultra.eventually_or_eventually_not _).resolve_left fun hn => hmin ξ hn hξ
  obtain ⟨b,hb'⟩ := p.avoid_label ξ
  exact L.eventually_mono (L.eventually_and (L.eventually_and hne hb) (hl.tail b))
    fun n hn => (le_of_not_gt hn.1.1).lt_of_ne (hb' n.down hn.2 hn.1.2).symm

theorem DirectedHeightCut.slice (r : DirectedHeightCut c L χ)
    (hl : FreeHeights L) (ξ : Cardinal.{u}) (hξ : ξ < χ) :
    IsCofinal {n ∈ (univ : Set ℕ) | ξ < c (n+1) ∧ c (n+1) < χ} := by
  intro b
  by_contra hn
  exact hl.ultra.1.not_eventually_false (L.eventually_mono
    (L.eventually_and (hl.tail b) (L.eventually_and (r.above ξ hξ) r.below))
    fun n hh => hn ⟨n.down,⟨trivial,hh.2⟩,hh.1⟩)

theorem DirectedHeightCut.base (r : DirectedHeightCut c L χ)
    (hl : FreeHeights L) (p : FirstGapLadder k μ S i t a e c) : k t < χ := by
  by_contra hn
  exact hl.ultra.1.not_eventually_false (L.eventually_mono r.below
    fun n hh => hn (((lt_finStep_succ _ _).trans_le (p.lower n.down)).trans hh))

end InfinitaryCombinatorics.PCF
