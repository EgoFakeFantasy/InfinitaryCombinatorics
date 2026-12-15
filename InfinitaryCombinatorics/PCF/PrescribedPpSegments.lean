import InfinitaryCombinatorics.PCF.PrescribedPpCuts

/-!
# Characterizing eventual Γ-closure by cuts on a fixed sequence

This is the closed-side counterpart of the club accumulation argument
in PrescribedPpCuts, after Sh:E12, 6.13. Keep the original cofinal
sequence, the completeness parameter, and ONE lower threshold for
every cut. The test in a segment applies to arbitrary intermediate
bases, not just to entries of the sequence.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {L θ δ σ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

/-- Restrict a fixed bound to club many prescribed endpoints, retaining
the very same threshold. The endpoints need not have cofinality at
least σ. -/
theorem GammaClosedBeyond.prescribed_club (h : GammaClosedBeyond L θ σ ξ)
    (hm : L.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hr : θ.IsRegular) (ht : θ ≤ ξ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < L) (he : ∀ η < L, ∃ i, η < k i) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, Order.IsSuccLimit i ∧
      (k i).IsSingular ∧ GammaClosedBeyond (k i) θ σ ξ := by
  classical
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hn : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  have heq := (cof_ord_of_cardinal_sequence hg hb he).trans ((Ordinal.cof_toType _).trans hd.cof_ord)
  have hP := h.cofinal hm.isSuccLimit (hu.trans_eq heq.symm) hr ht
  obtain ⟨C,hC,hacc⟩ := hc.club_accumulation hd hu hg hb he hP
  obtain ⟨z,hz⟩ := he _ (max_lt h.1 (heq.symm.trans_lt hm.cof_ord_lt))
  refine ⟨_,hC.inter hn (PcfProject.isClub_Ici z),fun i hi => ?_⟩
  obtain ⟨hl,ha⟩ := hacc i hi.1
  obtain ⟨hxi,hδ⟩ := max_lt_iff.mp (hz.trans_le (hg.monotone hi.2))
  exact ⟨hl,hc.singular hg hl hu hδ,gammaClosedBeyond_of_limit hxi ha⟩

/-- This club property on any one given continuous cofinal sequence is
also sufficient. The forward direction may enlarge the threshold once,
not separately for each endpoint. -/
theorem eventuallyGammaClosed_iff_prescribed_club (hm : L.IsSingular)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hr : θ.IsRegular) (ht : θ < L)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < L) (he : ∀ η < L, ∃ i, η < k i) :
    EventuallyGammaClosed L θ σ ↔
      ∃ ξ < L, θ ≤ ξ ∧ ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C,
        Order.IsSuccLimit i ∧ (k i).IsSingular ∧ GammaClosedBeyond (k i) θ σ ξ := by
  constructor
  · rintro ⟨ζ,hζ,h⟩
    have h' : GammaClosedBeyond L θ σ (max θ ζ) :=
      ⟨max_lt ht hζ,fun η hη => h η ((le_max_right _ _).trans_lt hη)⟩
    exact ⟨_,h'.1,le_max_left _ _,h'.prescribed_club hm hd hu hr (le_max_left _ _) hg hc hb he⟩
  rintro ⟨ξ,hξ,_,C,hC,h⟩
  refine ⟨ξ,hξ,fun η hη hL hs hσ hθ => ?_⟩
  obtain ⟨i,hi⟩ := he _ hL
  obtain ⟨j,hj,hij⟩ := hC.isCofinal i
  exact (((h j hj).2.2).2 η hη (hi.trans_le (hg.monotone hij)) hs hσ hθ).trans (hb j)

end InfinitaryCombinatorics.PCF
