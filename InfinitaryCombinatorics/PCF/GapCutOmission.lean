import InfinitaryCombinatorics.PCF.GapAnchor

/-!
# Unbounded forced stationary defects at every extension of the original ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}

/-- The law U is arbitrary and is not changed after the missing
cofinality has been found. The original Fréchet readings remain in c. -/
def GapCutOmission (k : Point δ → Cardinal.{u}) (i t : Point δ)
    (a : ℕ) (e : ℕ → Point δ) (c : ℕ → Cardinal.{u}) : Prop :=
  ∀ U : Ideal (Point δ), U.IsUltrafilterDual → ((Ideal.finiteSet ℕ).pushforward e).Le U →
    ∀ R : ℕ, ∃ n ≥ R, ∃ r ≥ R,
      ForcedLowCuts ((Ideal.finiteSet ℕ).pushforward e) U k (a+n) (k i) (c (n+1)) (finStep (k t) (r+1))

theorem FirstGapLadder.rigidity (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hs : ∀ m, (k (e m)).IsSingular) :
    GapAnchor k t a c ∨ GapCutOmission k i t a e c := by
  classical
  refine or_iff_not_imp_left.mpr fun hn U hu he R => ?_
  have hi : ℵ₀ ≤ #(Point δ) := h.uncountable.le.trans (mk_ord_toType _).ge
  haveI : Infinite (Point δ) := infinite_iff.mpr hi
  obtain ⟨V,hV,_⟩ := p.toStationRowLadder.read (n := 0) (m := 0) (fun _ => rfl)
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hV.strict_limit)
  have hsing := h.continuous.singular h.strict hlim h.uncountable (h.large i)
  have hc (ρ) (hρ : ρ < k i) : ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => ρ < k j := by
    obtain ⟨j,hj,hj'⟩ := h.continuous i hlim _ hρ
    exact ((Ideal.finiteSet ℕ).pushforward e).eventually_mono (p.finalSeg _ hj) fun _ h' => hj'.trans (h.strict h')
  obtain ⟨n,hn',r,hr,hl,ho⟩ := p.prefix_omission h hn hu he R
  have hs' : U.Eventually fun j => (k j).IsSingular :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall hs)
  exact ⟨n,hn',r,hr,forced_low_cuts (Ideal.finiteSet_isProper.pushforward _) he hu h.aleph hs' hsing (h.size i) hc
    (finStep_regular (h.aleph t) r) ((h.strict p.later).trans (lt_finStep_succ _ _))
    hl (p.actual (n+1)) (p.stable U hu he (n+1)) ho⟩

end InfinitaryCombinatorics.PCF
