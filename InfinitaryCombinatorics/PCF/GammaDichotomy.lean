import InfinitaryCombinatorics.PCF.GammaNoHoles

/-!
# The pseudopower dichotomy

Eisworth, *The Pseudopower Dichotomy*, Definitions 3.1.2 and 4.2.1,
Lemma 4.1.1. We prove stabilization of the entire spectrum, not just its
supremum: a least possible excess target would have to occur unboundedly
often, contradicting continuity. The argument does not require σ regular.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {μ η θ σ τ ξ : Cardinal.{u}}

/-- No intermediate singular base of the specified cofinality can reach μ. -/
def GammaClosedBeyond (μ θ σ ξ : Cardinal.{u}) : Prop :=
  ξ < μ ∧ ∀ η, ξ < η → η < μ → η.IsSingular → σ ≤ η.ord.cof →
    η.ord.cof < θ → ppGammaStrict η θ σ < μ

def EventuallyGammaClosed (μ θ σ : Cardinal.{u}) : Prop :=
  ∃ ξ, GammaClosedBeyond μ θ σ ξ

/-- The set X of Definition 4.2.1. The right hand side of the equivalence
is the spectrum at η with all cardinals strictly below μ⁺ removed. -/
def gammaPoints (μ θ σ : Cardinal.{u}) : Set Cardinal.{u} :=
  {η | η.IsSingular ∧ σ ≤ η.ord.cof ∧ η.ord.cof < θ ∧ θ < η ∧ η < μ ∧
    EventuallyGammaClosed η θ σ ∧
    ∀ τ, GammaRepresentable μ θ σ τ ↔ μ < τ ∧ GammaRepresentable η θ σ τ}

/-- Once η is large enough, no target strictly above μ in the spectrum at η
can be absent at μ. This direction does not need ppΓ(η) ≥ μ. -/
theorem gamma_eventual_descent (hm : μ.IsSingular) (hlt : θ < μ) (hr : θ.IsRegular)
    (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    ∃ ξ < μ, ∀ η, ξ < η → η < μ → ∀ τ, μ < τ → GammaRepresentable η θ σ τ →
      GammaRepresentable μ θ σ τ := by
  classical
  by_contra! hn
  let S := {τ | μ < τ ∧ τ.IsRegular ∧ ¬GammaRepresentable μ θ σ τ}
  have hs : S.Nonempty := by
    obtain ⟨_,_,_,τ,hl,h,h'⟩ := hn θ hlt
    exact ⟨τ,hl,h.2.2.1,h'⟩
  obtain ⟨τ,⟨hl,ht,hnot⟩,hmin⟩ := Cardinal.lt_wf.has_min S hs
  apply hnot
  refine GammaRepresentable.continuous hm hlt.le hr hlo hhi ht hl ?_
  intro ξ hξ
  obtain ⟨η,hξη,hημ,ν,hν,h,hn'⟩ := hn ξ hξ
  have hτν : τ ≤ ν := le_of_not_gt (hmin ν ⟨hν,h.2.2.1,hn'⟩)
  exact ⟨η,hημ,hξη,h.no_holes ht (hημ.trans hl) hτν⟩

/-- Above every cut take the *least* base at which closure fails.
Inverse monotonicity forces that base to be closed beyond the cut. -/
theorem exists_gammaClosedBeyond (h : ¬EventuallyGammaClosed μ θ σ)
    (hr : θ.IsRegular) (hξ : ξ < μ) (hθ : θ ≤ ξ) :
    ∃ η, η.IsSingular ∧ σ ≤ η.ord.cof ∧ η.ord.cof < θ ∧ ξ < η ∧ η < μ ∧
      GammaClosedBeyond η θ σ ξ ∧ μ ≤ ppGammaStrict η θ σ := by
  classical
  let S := {η | η.IsSingular ∧ σ ≤ η.ord.cof ∧ η.ord.cof < θ ∧ ξ < η ∧ η < μ ∧
    μ ≤ ppGammaStrict η θ σ}
  have hs : S.Nonempty := by
    by_contra he
    apply h
    refine ⟨ξ,hξ,fun η hl hu hm hlo hhi => lt_of_not_ge fun hn => ?_⟩
    exact he ⟨η,hm,hlo,hhi,hl,hu,hn⟩
  obtain ⟨η,⟨hm,hlo,hhi,hl,hu,hpp⟩,hmin⟩ := Cardinal.lt_wf.has_min S hs
  refine ⟨η,hm,hlo,hhi,hl,hu,⟨hl,?_⟩,hpp⟩
  intro ν hξν hνη hn hσ hν
  exact lt_of_not_ge fun hle => hmin ν ⟨hn,hσ,hν,hξν,hνη.trans hu,
    hpp.trans (ppGammaStrict_inverse_mono hn (hθ.trans hξν.le) hr hνη hle)⟩ hνη

/-- Supremum equality follows from, but need not imply, equality of the
spectra above μ. In particular this argument does not assume attainment. -/
theorem ppGammaStrict_eq_of_mem_gammaPoints (hm : μ.IsSingular)
    (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) (h : η ∈ gammaPoints μ θ σ) :
    ppGammaStrict μ θ σ = ppGammaStrict η θ σ := by
  obtain ⟨_,_,_,_,_,_,he⟩ := h
  apply le_antisymm
  · exact csSup_le' fun τ h => ((he τ).mp h).2.le_pp
  refine csSup_le' fun τ h => ?_
  rcases le_or_gt τ μ with hl | hl
  · exact hl.trans ((Order.lt_succ _).le.trans (ppGammaStrict_lower hm hlo hhi))
  exact ((he τ).mpr ⟨hl,h⟩).le_pp

/-- Exactly one alternative holds (Eisworth, Lemma 4.1.1). -/
theorem pseudopower_dichotomy (hm : μ.IsSingular) (hlt : θ < μ)
    (hr : θ.IsRegular) (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    ¬EventuallyGammaClosed μ θ σ ↔ ∀ ξ < μ, ∃ η ∈ gammaPoints μ θ σ, ξ < η := by
  constructor
  · intro h ξ hξ
    obtain ⟨ρ,hρ,hd⟩ := gamma_eventual_descent hm hlt hr hlo hhi
    let ζ := max θ (max ρ ξ)
    have hu : ζ < μ := max_lt hlt (max_lt hρ hξ)
    obtain ⟨η,hm',hlo',hhi',hl,hu',hc,hpp⟩ :=
      exists_gammaClosedBeyond h hr hu (le_max_left _ _)
    have hθ : θ < η := (le_max_left _ _).trans_lt hl
    have hρη : ρ < η := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hl)
    have hξη : ξ < η := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hl)
    refine ⟨η,⟨hm',hlo',hhi',hθ,hu',⟨ζ,hc⟩,?_⟩,hξη⟩
    exact fun τ => ⟨fun ht => ⟨ht.2.1,ht.inverse_mono hm' hθ.le hr hu' hpp⟩,
      fun ht => hd η hρη hu' τ ht.1 ht.2⟩
  · rintro h ⟨ξ,hξ,hc⟩
    obtain ⟨η,⟨hm',hlo',hhi',_,hu,_,he⟩,hl⟩ := h ξ hξ
    exact (hc η hl hu hm' hlo' hhi').not_ge
      ((Order.lt_succ μ).le.trans ((he _).mp (GammaRepresentable.succ hm hlo hhi)).2.le_pp)

end InfinitaryCombinatorics.PCF
