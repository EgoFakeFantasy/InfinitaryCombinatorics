import InfinitaryCombinatorics.PCF.HeightCutRepresentation

/-!
# The support of a nonconstant block limit converges to one original cut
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

/-- A finite-successor address is unique because both the original
enumeration and each fixed finite shift are strictly increasing. -/
theorem LandsAt.unique (hy : LandsAt k t a c ν d)
    (hz : LandsAt k t a c σ d) (hg : StrictMono k) : ν = σ := by
  obtain ⟨l,_,hl,hν⟩ := hy
  obtain ⟨r,_,hr,hσ⟩ := hz
  have eq : l = r := hg.injective ((finStep_strictMono_base (a+d+1)).injective
    (hl.symm.trans hr))
  subst r
  exact hν.symm.trans hσ

theorem DirectedHeightCut.single_block (r : DirectedHeightCut c L χ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (ha : ReceiverAccumulation c ν χ univ) (hy : χ < μ)
    (hn : ¬ ∀ ξ < χ, omegaStep ξ < χ) :
    L.Eventually fun n => LandsAt k t a c ν n.down := by
  push Not at hn
  obtain ⟨ξ,hξ,hχ⟩ := hn
  apply L.eventually_mono (L.eventually_and (r.above _ hξ) r.below)
  intro n hh
  obtain ⟨s,hs,he⟩ := p.address n.down (hh.2.trans hy)
  have hξ' := (hh.1.trans_eq he).trans (finStep_lt_omegaStep _ _)
  have hbase := (lt_finStep_succ _ _).trans (he.symm.trans_lt hh.2)
  have ho := le_antisymm (omegaStep_le hbase ha.singular)
    (hχ.trans (omegaStep_le hξ' (omegaStep_singular (h.aleph s))))
  exact ⟨s,hs,he,le_antisymm (Order.succ_le_of_lt (ho.trans_lt ha.smaller))
    (ha.bound.trans_eq ((congrArg pseudopower ho.symm).trans (h.vertical s)))⟩

theorem DirectedHeightCut.addresses (r : DirectedHeightCut c L χ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hy : χ < μ) (hc : ∀ ξ < χ, omegaStep ξ < χ)
    (j : Point δ) (hj : k j < χ) :
    L.Eventually fun n => ∃ s ≥ t, j < s ∧ k s < χ ∧
      c (n.down+1) = finStep (k s) (a+n.down+1) ∧ omegaStep (k s) < χ := by
  apply L.eventually_mono (L.eventually_and (r.above _ (hc _ hj)) r.below)
  intro n hh
  obtain ⟨s,hs,he⟩ := p.address n.down (hh.2.trans hy)
  have hω := (hh.1.trans_eq he).trans (finStep_lt_omegaStep _ _)
  have hk := (lt_finStep_succ _ _).trans (he.symm.trans_lt hh.2)
  exact ⟨s,hs,lt_of_not_ge fun hn => hω.not_ge (omegaStep_monotone
    (h.strict.monotone hn)),hk,he,hc _ hk⟩

end InfinitaryCombinatorics.PCF
