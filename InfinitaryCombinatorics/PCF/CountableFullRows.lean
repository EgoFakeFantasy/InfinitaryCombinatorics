import InfinitaryCombinatorics.PCF.StripeFullJump

/-!
# Reflecting full row jumps to countable cofinality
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

/-- Uncountable source cuts descend to countable ones by intersecting
a frozen local club with the accumulation points of a cofinal stripe.
This does not intersect stationary sets, nor assume the stripe belongs
to the original law. -/
theorem TracePlateau.countable_full_rows (p : TracePlateau k μ G T d)
    (h : CutRowData k μ G C) (hc : IsClub C) (hd : δ.IsRegular)
    (hf : FiniteRowClub k μ) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hbad : ¬ OmegaOneClub k μ) :
    ∃ a ≥ d, PcfProject.Stationary {i | Order.cof (Iio i) = ℵ₀ ∧
      ∃ U, CutLaw T i U ∧ ∃ τ, FullRowsOn k U i a τ} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne h.uncountable.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr h.uncountable : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  obtain ⟨_,_,a,ha,hs⟩ := p.stationary_full_rows hf h.singular hd h.uncountable h.large
    h.below h.strict h.continuous he h.vertical h.system hbad
  let Y := {i | Order.cof (Iio i) = ℵ₀ ∧
    ∃ b ≥ d, ∃ U, CutLaw T i U ∧ ∃ τ, FullRowsOn k U i b τ}
  have hy : PcfProject.Stationary Y := by
    intro A hA
    have hAC := hA.inter hcf hc
    obtain ⟨i,⟨_,_,_,W,hW,_,τ,ht⟩,hi⟩ := hs _ (strictLimitPoints_isClub hcf hAC.isCofinal)
    rcases (aleph0_le_cof_initial hi).eq_or_lt with hl|hu
    · exact ⟨i,⟨hl.symm,a,ha,W,hW,τ,ht⟩,
        (strictLimitPoints_subset_of_dirSupClosed hAC.dirSupClosed hi).1⟩
    have hh : horizontalRow k 0 i < τ :=
      (finStep_lt_omegaStep (omegaStep (k i)) 1).trans ht.2.1
    obtain ⟨D,f⟩ := h.local_club hu
    obtain ⟨X,hX,_,m,w⟩ := h.raw_stripe hu hW ht.1 hh
      (W.eventually_of_forall (fun _ => trivial))
    obtain ⟨j,hj,hD,hx,hE⟩ := countable_stations_reflect hu _
      (f.club.inter hu.ne' ((w.local_acc hu).inter hu.ne' (initial_club_at_accumulation hAC hi)))
    have hj' : StripeStation C i D j.val := Or.inr ⟨hE.2,j.property,hD⟩
    obtain ⟨Z,hZ⟩ := prefix_cut_exists (show j.val ∈ StrictLimitPoints X from hx)
    have hsub : X ⊆ T := hX.trans inter_subset_left
    exact ⟨j.val,⟨hj,max m d,le_max_right _ _,Z,hZ.enlarge hsub,
      w.full_rows h p f hj' hsub hZ⟩,hE.1⟩
  choose! g hg hw using fun i (hi : i ∈ Y) => hi.2
  obtain ⟨b,E,hE,hS,heq⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hy
  obtain ⟨i,hi,_⟩ := stationary_meets_club hS IsClub.univ
  refine ⟨b,(hg i (hE hi)).trans_eq (heq hi),stationary_mono ?_ hS⟩
  intro l hl
  exact ⟨(hE hl).1,(show g l = b from heq hl) ▸ hw l (hE hl)⟩

end InfinitaryCombinatorics.PCF
