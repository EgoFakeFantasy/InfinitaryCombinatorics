import InfinitaryCombinatorics.PCF.PrescribedPpCuts

/-!
# Propagation to cofinality strata on the same sequence

At a regular width below cf L, cofinal occurrences of a large ordinary
pseudopower at *one* index cofinality force a club of such occurrences
at that cofinality and every higher one. This is a consequence of the
mixed-width argument, not part of the wording of Sh:E12, 6.13.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {L θ δ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

/-- The threshold for closure can be tested on just one cofinality
stratum, with the ordinary pseudopower rather than a widened one. -/
theorem not_closed_iff_cofinal_pp (hm : L.IsSingular) (hd : δ.IsRegular)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < L) (he : ∀ ξ < L, ∃ i, ξ < k i)
    (hr : θ.IsRegular) (hl : θ < δ) :
    ¬ EventuallyGammaClosed L (Order.succ θ) ℵ₀ ↔
    IsCofinal {i | Order.IsSuccLimit i ∧ (k i).IsSingular ∧
      Order.cof (Iio i) = θ ∧ L ≤ pseudopower (k i)} := by
  classical
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hu := hr.aleph0_le.trans_lt hl
  have hδ := (cof_ord_of_cardinal_sequence hg hb he).trans ((Ordinal.cof_toType _).trans hd.cof_ord)
  have ht := hl.trans (hδ.symm.trans_lt hm.cof_ord_lt)
  have hn : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  constructor
  · intro h
    obtain ⟨C,hC,hp⟩ := (not_closed_iff_club_pp hm hd hu hg hc hb he hr.aleph0_le ht).mp h
    intro z
    have hD := hC.inter hn (PcfProject.isClub_Ici z)
    obtain ⟨i,hi,hlim⟩ := club_cof_point hr hd hl hD
    have hm' := strictLimitPoints_subset_of_dirSupClosed hD.dirSupClosed hlim
    obtain ⟨hs,hsing,hb'⟩ := hp i hm'.1
    have heq := (hc.cof_eq_at hg hs).trans hi
    rw [add_eq_max hr.aleph0_le,max_eq_right heq.ge] at hb'
    exact ⟨i,⟨hs,hsing,hi,hb'⟩,hm'.2⟩
  intro h
  rintro ⟨ξ,hξ,hcl⟩
  obtain ⟨z,hz⟩ := he _ (max_lt ht hξ)
  obtain ⟨i,⟨hi,hs,ho,hp⟩,hz'⟩ := h z
  have hco := (hc.cof_eq_at hg hi).trans ho
  have hlo := max_lt_iff.mp (hz.trans_le (hg.monotone hz'))
  have hm' := hcl _ hlo.2 (hb i) hs (isRegular_cof (isSuccLimit_ord hs.aleph0_le)).aleph0_le
    (Order.lt_succ_iff.mpr hco.le)
  rw [ppGammaStrict_aleph0 hs hlo.1,← hco] at hm'
  exact hp.not_gt hm'

/-- Unbounded occurrences at cofinality θ yield simultaneous
club-many occurrences at cofinalities ≥ θ. In particular, θ = ω
gives ordinary pseudopowers above L at *all* cuts of one club. -/
theorem cofinal_pp_iff_club_above (hm : L.IsSingular) (hd : δ.IsRegular)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < L) (he : ∀ ξ < L, ∃ i, ξ < k i)
    (hr : θ.IsRegular) (hl : θ < δ) :
    IsCofinal {i | Order.IsSuccLimit i ∧ (k i).IsSingular ∧
      Order.cof (Iio i) = θ ∧ L ≤ pseudopower (k i)} ↔
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, Order.IsSuccLimit i ∧ (k i).IsSingular ∧
      (θ ≤ Order.cof (Iio i) → L ≤ pseudopower (k i)) := by
  classical
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hu := hr.aleph0_le.trans_lt hl
  have hδ := (cof_ord_of_cardinal_sequence hg hb he).trans ((Ordinal.cof_toType _).trans hd.cof_ord)
  have ht := hl.trans (hδ.symm.trans_lt hm.cof_ord_lt)
  have hn : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  constructor
  · intro hp
    have h := (not_closed_iff_cofinal_pp hm hd hg hc hb he hr hl).mpr hp
    obtain ⟨C,hC,hp'⟩ := (not_closed_iff_club_pp hm hd hu hg hc hb he hr.aleph0_le ht).mp h
    refine ⟨C,hC,fun i hi => ?_⟩
    obtain ⟨hs,hsing,hb'⟩ := hp' i hi
    refine ⟨hs,hsing,fun hi' => ?_⟩
    rw [add_eq_max hr.aleph0_le,max_eq_right (hi'.trans_eq (hc.cof_eq_at hg hs).symm)] at hb'
    exact hb'
  rintro ⟨C,hC,h⟩ z
  have hD := hC.inter hn (PcfProject.isClub_Ici z)
  obtain ⟨i,hi,hlim⟩ := club_cof_point hr hd hl hD
  have hm' := strictLimitPoints_subset_of_dirSupClosed hD.dirSupClosed hlim
  obtain ⟨hs,hsing,hp⟩ := h i hm'.1
  exact ⟨i,⟨hs,hsing,hi,hp hi.ge⟩,hm'.2⟩

end InfinitaryCombinatorics.PCF
