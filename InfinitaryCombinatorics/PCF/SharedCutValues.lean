import InfinitaryCombinatorics.PCF.SharedCutOmission

/-!
# The common support reads all late rows between the jump and its own terminal value
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

theorem SharedCutAnchor.values (z : SharedCutAnchor k μ G E p i a)
    (h : CutRowData k μ G C) (q : TracePlateau k μ G E d) (ha : d ≤ a)
    (hx : X ⊆ E) (hu : CutLaw X i U)
    (he : ∀ n ≥ a, U.Eventually fun l => (l,n+1) ∉ G (horizontalRow k 0 i)) :
    ∃ τ, FullRowsOn k U i a τ := by
  obtain ⟨τ,hτ,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun x => rowArray_regular h.aleph (x,0)) hu.ultra
  have hall (n : ℕ) (hn : a ≤ n) : ∃ ν ≤ τ,
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) ∧
        finStep (omegaStep (k i)) (n+1) ≤ ν := by
    obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
      (fun t => finStep_regular (h.aleph t) n) hu.ultra
    exact ⟨ν,q.pure_le_terminal h.aleph h.size h.system (hu.enlarge hx) ht (ha.trans hn) hv,
      hv,z.high h q hx hu hn (he n hn) hv⟩
  refine ⟨τ,ht,?_,hall⟩
  refine lt_of_le_of_ne ?_ (fun heq =>
    (omegaStep_singular ((h.aleph i).trans (lt_omegaStep _).le)).not_isRegular (heq.symm ▸ hτ))
  by_contra! hlt
  obtain ⟨n,hn⟩ := below_omegaStep hlt
  obtain ⟨ν,hv,_,hν⟩ := hall (max a n) (le_max_left _ _)
  exact hn.not_ge ((((finStep_strictMono _).monotone
    (Nat.succ_le_succ (le_max_right a n))).trans hν).trans hv)

end InfinitaryCombinatorics.PCF
