import InfinitaryCombinatorics.PCF.SharedCutFilter

/-!
# All tail laws at a target preserve its omitted upper hat
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

/-- Retain the original range, including labels based at successor
addresses after i. Only m ≥ n is needed in the first block. -/
theorem SharedCutAnchor.high (z : SharedCutAnchor k μ G E p i a)
    (h : CutRowData k μ G C) (q : TracePlateau k μ G E d)
    (hx : X ⊆ E) (hu : CutLaw X i U) (hn : a ≤ n)
    (hm' : U.Eventually fun l => (l,n+1) ∉ G (horizontalRow k 0 i))
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν)) :
    finStep (omegaStep (k i)) (n+1) ≤ ν := by
  by_contra! hlo
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) z.limit)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large i)
  have hν := hlo.trans (finStep_lt z.below h.singular _)
  have hf := hu.lower h.continuous h.strict hl hs (fun j => finStep_regular (h.aleph j) n)
    (fun _ => lt_finStep_succ _ n) ht
  have hr := q.rows n ν hν ⟨U,hu.ultra,fun hw =>
    (hu.ultra.small_iff_not_eventually _).mp hw
      (U.eventually_mono hu.sites fun _ hp => hx hp.1),ht⟩
  obtain ⟨m,hm,hv⟩ := finite_level_of_row hs hf hlo hr
  have hh := pairedRow_generator h.aleph h.size h.system hu.ultra ht
  rw [hv] at hh
  exact hu.ultra.1.not_eventually_of_forall_not
    (fun l hx' => hx'.1 (h.system.transitive _ (i,m+1) (z.own _ (hn.trans hm)) hx'.2))
    (U.eventually_and hm' hh)

end InfinitaryCombinatorics.PCF
