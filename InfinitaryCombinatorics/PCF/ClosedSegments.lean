import InfinitaryCombinatorics.PCF.GammaDichotomy

/-!
# Cofinally many endpoints for a pseudopower bound

Shelah, Sh:E12, 6.13(a). A bound at a singular limit of uncountable
cofinality has cofinally many closed endpoints with *the same* lower
threshold. No restriction on the cofinality of the endpoint is used.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {L θ σ ξ : Cardinal.{u}}

/-- Even when there are at least cf L many bases in the interval, one
strict upper bound below L works for the whole interval. Use the least
crossing and inverse monotonicity, not an unrestricted supremum. -/
theorem GammaClosedBeyond.bounded (h : GammaClosedBeyond L θ σ ξ)
    (hL : Order.IsSuccLimit L) (hr : θ.IsRegular) (ht : θ ≤ ξ) (ρ) (hρ : ρ < L) :
    ∃ b < L, ρ < b ∧ ∀ η, ξ < η → η < ρ → η.IsSingular → σ ≤ η.ord.cof →
      η.ord.cof < θ → ppGammaStrict η θ σ < b := by
  let S := {η | ξ < η ∧ η < ρ ∧ η.IsSingular ∧ σ ≤ η.ord.cof ∧ η.ord.cof < θ ∧
    ρ ≤ ppGammaStrict η θ σ}
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨_,hL.succ_lt hρ,Order.lt_succ _,fun η hl hu hs ho hi => ?_⟩
    exact Order.lt_succ_of_le (le_of_not_gt fun hh =>
      (eq_empty_iff_forall_notMem.mp he η) ⟨hl,hu,hs,ho,hi,hh.le⟩)
  obtain ⟨ν,⟨hl,hu,hs,ho,hi,hp⟩,hmin⟩ := Cardinal.lt_wf.has_min S hne
  refine ⟨_,hL.succ_lt (h.2 _ hl (hu.trans hρ) hs ho hi),hp.trans_lt (Order.lt_succ _),?_⟩
  intro η h₁ h₂ h₃ h₄ h₅
  apply Order.lt_succ_of_le
  rcases lt_or_ge (ppGammaStrict η θ σ) ρ with hlt | hge
  · exact hlt.le.trans hp
  have hle := le_of_not_gt (hmin η ⟨h₁,h₂,h₃,h₄,h₅,hge⟩)
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  exact ppGammaStrict_inverse_mono hs (ht.trans hl.le) hr hlt (h₂.le.trans hp)

/-- At uncountable cofinality, the bounds for bounded subintervals
yield arbitrarily large closed endpoints. -/
theorem GammaClosedBeyond.cofinal (h : GammaClosedBeyond L θ σ ξ)
    (hL : Order.IsSuccLimit L) (hu : ℵ₀ < L.ord.cof) (hr : θ.IsRegular) (ht : θ ≤ ξ)
    (ρ) (hρ : ρ < L) : ∃ ν < L, ρ < ν ∧ GammaClosedBeyond ν θ σ ξ := by
  classical
  choose! f hf hstep using h.bounded hL hr ht
  let b : ℕ → Cardinal.{u} := Nat.rec (Order.succ (max ρ ξ)) (fun _ t => f t)
  have hb (n) : b n < L := by
    induction n with
    | zero => exact hL.succ_lt (max_lt hρ h.1)
    | succ n ih => exact hf _ ih
  let ν := ⨆ n : ULift.{u} ℕ, b n.down
  have hsmall : #(ULift.{u} ℕ) < L.ord.cof := by simpa using hu
  have hle (n) : b n ≤ ν := le_ciSup (f := fun t : ULift.{u} ℕ => b t.down)
    Cardinal.bddAbove_of_small ⟨n⟩
  refine ⟨ν,iSup_lt_of_lt_cof_ord hsmall (fun i => hb i.down),
    (Order.lt_succ_of_le (le_max_left _ _)).trans_le (hle 0),
    (Order.lt_succ_of_le (le_max_right _ _)).trans_le (hle 0),?_⟩
  intro η h₁ h₂ h₃ h₄ h₅
  have hex : ∃ n, η < b n := by
    by_contra! hn
    exact h₂.not_ge (ciSup_le' fun x => hn x.down)
  obtain ⟨n,hn⟩ := hex
  exact ((hstep _ (hb n)).2 η h₁ hn h₃ h₄ h₅).trans_le (hle (n+1))

/-- Closure is preserved at any positive accumulation point. -/
theorem gammaClosedBeyond_of_limit {ν : Cardinal.{u}} (hν : ξ < ν)
    (h : ∀ η < ν, ∃ τ < ν, η < τ ∧ GammaClosedBeyond τ θ σ ξ) :
    GammaClosedBeyond ν θ σ ξ := by
  refine ⟨hν,fun η h₁ h₂ h₃ h₄ h₅ => ?_⟩
  obtain ⟨τ,ht,hl,hτ⟩ := h _ h₂
  exact (hτ.2 _ h₁ hl h₃ h₄ h₅).trans ht

end InfinitaryCombinatorics.PCF
