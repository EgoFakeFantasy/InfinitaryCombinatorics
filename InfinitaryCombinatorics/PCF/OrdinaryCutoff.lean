import InfinitaryCombinatorics.PCF.PpStrata

/-!
# A sequence-independent threshold for large ordinary pseudopowers

Fix a singular L of uncountable cofinality δ. The first regular
width below δ at which the mixed closure condition fails, with δ
as the default, is intrinsic to L. This file computes it by testing
ordinary pseudopowers on any continuous cofinal sequence.
This is a consequence of the argument of Sh:E12, 6.13.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {L ρ δ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

/-- The default δ is included even if every smaller width is closed. -/
def PpCutoff (L δ ρ : Cardinal.{u}) : Prop :=
  ρ.IsRegular ∧ ρ ≤ δ ∧
    (∀ θ < ρ, θ.IsRegular → EventuallyGammaClosed L (Order.succ θ) ℵ₀) ∧
    (ρ < δ → ¬ EventuallyGammaClosed L (Order.succ ρ) ℵ₀)

theorem ppCutoff_exists (L : Cardinal.{u}) (hd : δ.IsRegular) : ∃ ρ, PpCutoff L δ ρ := by
  classical
  let S := {θ | θ.IsRegular ∧ (θ = δ ∨ (θ < δ ∧ ¬ EventuallyGammaClosed L (Order.succ θ) ℵ₀))}
  obtain ⟨ρ,⟨hr,h⟩,hmin⟩ := Cardinal.lt_wf.has_min S ⟨δ,hd,Or.inl rfl⟩
  have hle := h.elim (fun h => h.le) (fun h => h.1.le)
  refine ⟨ρ,hr,hle,?_,?_⟩
  · intro θ ht hr'
    by_contra hn
    exact hmin θ ⟨hr',Or.inr ⟨ht.trans_le hle,hn⟩⟩ ht
  exact fun hl => (h.resolve_left hl.ne).2

theorem PpCutoff.unique {σ : Cardinal.{u}} (h : PpCutoff L δ ρ) (g : PpCutoff L δ σ) : ρ = σ := by
  rcases lt_trichotomy ρ σ with hlt | heq | hgt
  · exact (h.2.2.2 (hlt.trans_le g.2.1) (g.2.2.1 _ hlt h.1)).elim
  · exact heq
  exact (g.2.2.2 (hgt.trans_le h.2.1) (h.2.2.1 _ hgt g.1)).elim

/-- All higher strata work on the same club. No width at the
uncountable cofinality δ itself is tested when the cutoff is δ. -/
theorem PpCutoff.club_above (h : PpCutoff L δ ρ)
    (hm : L.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < L) (he : ∀ ξ < L, ∃ i, ξ < k i) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, Order.IsSuccLimit i ∧ (k i).IsSingular ∧
      (ρ ≤ Order.cof (Iio i) → L ≤ pseudopower (k i)) := by
  rcases h.2.1.eq_or_lt with heq | hl
  · subst ρ
    letI := point_nonempty hd
    letI := Cardinal.noMaxOrder hd.aleph0_le
    have hn : Order.cof (Point δ) ≠ ℵ₀ :=
      ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
    have hδ := (cof_ord_of_cardinal_sequence hg hb he).trans ((Ordinal.cof_toType _).trans hd.cof_ord)
    obtain ⟨t,ht⟩ := he δ (hδ.symm.trans_lt hm.cof_ord_lt)
    have hE := strictLimitPoints_isClub hn (show IsCofinal (univ : Set (Point δ)) from
      fun i => ⟨i,mem_univ _,le_rfl⟩)
    refine ⟨_,hE.inter hn (PcfProject.isClub_Ici t),fun i hi => ?_⟩
    have hl := isSuccLimit_of_mem_strictLimitPoints_univ hi.1
    exact ⟨hl,hc.singular hg hl hu (ht.trans_le (hg.monotone hi.2)),fun hh =>
      ((initial_small i).not_ge (hh.trans (Order.cof_le_cardinalMk _))).elim⟩
  exact (cofinal_pp_iff_club_above hm hd hg hc hb he h.1 hl).mp
    ((not_closed_iff_cofinal_pp hm hd hg hc hb he h.1 hl).mp (h.2.2.2 hl))

end InfinitaryCombinatorics.PCF
