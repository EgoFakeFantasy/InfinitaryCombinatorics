import InfinitaryCombinatorics.PCF.CountableTerminalCertificates

/-!
# From a raw cut stripe to simultaneous full jumps without a tower
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}
  {D : Set (Iio i)} {a d : ℕ} {S : Set (Point δ)}

/-- A fixed row escaping the first block must get beyond the
corresponding successor of its endpoint. We use the original
finite-row range, not a guessed local exact value. -/
theorem TracePlateau.step_of_escape (p : TracePlateau k μ G T d)
    (h : CutRowData k μ G C) (hU : CutLaw T j U)
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν))
    (hh : horizontalRow k 0 j < ν) :
    finStep (omegaStep (k j)) (n+1) ≤ ν := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ T) hU.strict_limit)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large j)
  by_contra! hn
  have htop : omegaStep (k j) < μ := by
    letI := Cardinal.noMaxOrder h.uncountable.le
    obtain ⟨l,hjl⟩ := exists_gt j
    obtain ⟨m,hm,hlm⟩ := stationary_isCofinal p.stationary l
    exact (omegaStep_le (h.strict (hjl.trans_le hlm)) (p.singular _ hm)).trans_lt (h.below m)
  have hr := p.rows n ν (hn.trans (finStep_lt htop h.singular _)) ⟨U,hU.ultra,
    fun he => (hU.ultra.small_iff_not_eventually _).mp he
      (U.eventually_mono hU.sites fun _ hu => hu.1),hv⟩
  obtain ⟨m,_,he⟩ := finite_level_of_row hs
    ((base_lt_horizontalRow k 0 j).trans hh) hn hr
  exact (finStep_lt_omegaStep (k j) (m+1)).not_ge
    (((Order.le_succ _).trans hh.le).trans_eq he)

/-- Every actual tail law on the stripe suffices, even when the
new station has countable cofinality. -/
theorem RawCutStripe.full_rows (p : RawCutStripe k G i X d)
    (h : CutRowData k μ G C) (q : TracePlateau k μ G T a)
    (f : FrozenTrace k G C i D) (hj : StripeStation C i D j)
    (hs : X ⊆ T) (hU : CutLaw X j U) :
    ∃ τ, FullRowsOn k U j (max d a) τ := by
  obtain ⟨τ,hτ,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun x => rowArray_regular h.aleph (x,0)) hU.ultra
  have hall (n : ℕ) (hn : max d a ≤ n) : ∃ ν ≤ τ,
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) ∧
        finStep (omegaStep (k j)) (n+1) ≤ ν := by
    obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
      (fun t => finStep_regular (h.aleph t) n) hU.ultra
    have hh := p.above h f hj (PeakReadings.point_size h.aleph h.size) hU.strict_limit
      (hU.stripe (v := fun _ => n+1) (fun _ _ => Or.inr
        (Nat.lt_succ_of_le ((le_max_left d a).trans hn)))) hv
    exact ⟨ν,q.pure_le_terminal h.aleph h.size h.system (hU.enlarge hs) ht
      ((le_max_right _ _).trans hn) hv,hv,q.step_of_escape h (hU.enlarge hs) hv hh⟩
  refine ⟨τ,ht,?_,hall⟩
  refine lt_of_le_of_ne ?_ (fun he =>
    (omegaStep_singular ((h.aleph j).trans (lt_omegaStep _).le)).not_isRegular (he.symm ▸ hτ))
  by_contra! hlt
  obtain ⟨n,hn⟩ := below_omegaStep hlt
  obtain ⟨ν,hv,_,hν⟩ := hall (max (max d a) n) (le_max_left _ _)
  exact hn.not_ge ((((finStep_strictMono _).monotone
    (Nat.succ_le_succ (le_max_right (max d a) n))).trans hν).trans hv)

end InfinitaryCombinatorics.PCF
