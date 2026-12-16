import InfinitaryCombinatorics.PCF.SharedCutAnchor

/-!
# A single early station and a single floor, chosen before the countable batch
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

theorem TracePlateau.shared_anchor (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hc : IsClub C) (hd : δ.IsRegular)
    (hf : FiniteRowClub k μ) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hbad : ¬ OmegaOneClub k μ) :
    ∃ p ∈ E, ∃ a ≥ d, PcfProject.Stationary
      {i | SharedCutAnchor k μ G E p i a} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne h.uncountable.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr h.uncountable : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  obtain ⟨F,hF,ha⟩ := row_anchor_club hd h.uncountable h.large h.system q.stationary q.rows
  have q' := q.restrict (stationary_inter_isClub hcf q.stationary hF) inter_subset_left
  obtain ⟨b,_,hs⟩ := q'.countable_full_rows h hc hd hf he hbad
  let Z := {i | Order.cof (Iio i) = ℵ₀ ∧
    ∃ K, CutLaw (E ∩ F) i K ∧ ∃ τ, FullRowsOn k K i b τ}
  have aux (i) (hi : i ∈ Z) : ∃ p < i, p ∈ E ∧ ∃ a ≥ d, SharedCutAnchor k μ G E p i a := by
    obtain ⟨hi',K,hK,τ,ht⟩ := hi
    have hf' := strictLimitPoints_subset_of_dirSupClosed hF.dirSupClosed
      (strictLimitPoints_mono inter_subset_right hK.strict_limit)
    have hl : horizontalRow k 0 i < τ :=
      (finStep_lt_omegaStep (omegaStep (k i)) 1).trans ht.2.1
    obtain ⟨p,hp,hpi,ho⟩ := missing_anchor_of_jump h.aleph h.size h.system hK ht.1 hl
    exact ⟨p,hpi,hp.1,q.common_floor h hd hi' ho (ha i hf' p hp hpi) hpi⟩
  choose! f hlt hmem haux using aux
  obtain ⟨p,Y,hY,hy,hyf⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
    hcf (smallInitialSegments_ord_toType_of_isRegular hd) hs (f := f) hlt
  choose! g hge hg using haux
  obtain ⟨a,L,hL,hl,hla⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hy
  obtain ⟨i,hi⟩ := stationary_nonempty hl
  have hi' := hY (hL hi)
  refine ⟨p,(show f i = p from hyf (hL hi)) ▸ hmem i hi',a,
    (hge i hi').trans_eq (hla hi),PcfProject.stationary_mono ?_ hl⟩
  intro t ht
  change SharedCutAnchor k μ G E p t a
  rw [← show f t = p from hyf (hL ht),← show g t = a from hla ht]
  exact hg t (hY (hL ht))

end InfinitaryCombinatorics.PCF
