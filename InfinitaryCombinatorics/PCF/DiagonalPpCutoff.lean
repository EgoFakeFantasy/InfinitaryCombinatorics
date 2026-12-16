import InfinitaryCombinatorics.PCF.OrdinaryCutoff

/-!
# Simultaneous classification on one club

The low strata are handled by diagonal intersection, not by
intersecting δ clubs. The regular-index exception is explicitly
retained at a possible Mahlo length and removed at successor length.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Ordinal PcfProject
universe u
variable {L ρ δ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

/-- Closure at every smaller regular width gives a club on which
large *ordinary* pseudopowers occur only at or above the cutoff,
except possibly at regular indices when the cutoff is the default. -/
theorem PpCutoff.club_below (h : PpCutoff L δ ρ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < L) (he : ∀ ξ < L, ∃ i, ξ < k i) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, Order.IsSuccLimit i → (k i).IsSingular →
      L ≤ pseudopower (k i) → Order.cof (Iio i) < ρ →
      ρ = δ ∧ (Order.cof (Iio i)).ord = typeLT (Iio i) := by
  classical
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hn : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  let r (j : Point δ) := #(Iio j)
  have step (j : Point δ) : ∃ y, ∀ i ≥ y, (r j).IsRegular → r j < ρ →
      (k i).IsSingular → (k i).ord.cof = r j → pseudopower (k i) < L := by
    by_cases hh : (r j).IsRegular ∧ r j < ρ
    · obtain ⟨ξ,hξ,hcl⟩ := h.2.2.1 _ hh.2 hh.1
      obtain ⟨y,hy⟩ := he ξ hξ
      refine ⟨y,fun i hi _ _ hs hco => ?_⟩
      have hpp := hcl _ (hy.trans_le (hg.monotone hi)) (hb i) hs
        (isRegular_cof (isSuccLimit_ord hs.aleph0_le)).aleph0_le (Order.lt_succ_iff.mpr hco.le)
      rw [← hco,ppGammaStrict_cof hs] at hpp
      exact hpp
    exact ⟨j,fun _ _ a b => (hh ⟨a,b⟩).elim⟩
  choose f hf using step
  have hD := diagonalClubHypothesis_of_small_initial_segments hn
    (smallInitialSegments_ord_toType_of_isRegular hd) (fun j => Ici (f j)) (fun _ => PcfProject.isClub_Ici _)
  have large : ∃ t : Point δ, ∀ i ≥ t, ρ < δ → ρ.ord < typeLT (Iio i) := by
    by_cases hl : ρ < δ
    · have hb' : ρ.ord < typeLT (Point δ) := by
        rw [Ordinal.type_toType]
        exact Cardinal.ord_lt_ord.mpr hl
      obtain ⟨y,hy⟩ := Ordinal.typein_surj _ hb'
      obtain ⟨t,ht⟩ := exists_gt y
      exact ⟨t,fun _ hi _ => hy.symm.trans_lt ((typein_lt_typein _).mpr (ht.trans_le hi))⟩
    exact ⟨Classical.arbitrary _,fun _ _ hx => (hl hx).elim⟩
  obtain ⟨t,ht⟩ := large
  refine ⟨_,hD.inter hn (PcfProject.isClub_Ici t),fun i hi hi' hs hp hlo => ?_⟩
  have hle : (Order.cof (Iio i)).ord ≤ typeLT (Iio i) := by
    rw [Cardinal.ord_le,Ordinal.card_type]
    exact Order.cof_le_cardinalMk _
  have heq : (Order.cof (Iio i)).ord = typeLT (Iio i) := by
    apply le_antisymm hle
    apply le_of_not_gt
    intro hlt
    have hu' : (Order.cof (Iio i)).ord < typeLT (Point δ) := hlt.trans_le (Ordinal.type_set_le _)
    obtain ⟨j,hj⟩ := Ordinal.typein_surj _ hu'
    have hji : j < i := (typein_lt_typein _).mp (hj.trans_lt hlt)
    have hr : r j = Order.cof (Iio i) := by
      change typeLT (Iio j) = (Order.cof (Iio i)).ord at hj
      simpa only [r,Ordinal.card_type,card_ord] using congrArg Ordinal.card hj
    have he' := (hc.cof_eq_at hg hi').trans hr.symm
    exact hp.not_gt (hf j i (hi.1 j hji) (he' ▸ isRegular_cof (isSuccLimit_ord hs.aleph0_le))
      (hr.trans_lt hlo) hs he')
  exact ⟨le_antisymm h.2.1 (le_of_not_gt fun hl =>
    (Cardinal.ord_lt_ord.mpr hlo).not_ge ((ht i hi.2 hl).le.trans_eq heq.symm)),heq⟩

/-- One club suffices for all the ordinary classifications at once.
Only if the cutoff is δ do we leave out the regular index points. -/
theorem PpCutoff.classification (h : PpCutoff L δ ρ)
    (hm : L.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < L) (he : ∀ ξ < L, ∃ i, ξ < k i) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, Order.IsSuccLimit i ∧ (k i).IsSingular ∧
      ((ρ = δ → (Order.cof (Iio i)).ord ≠ typeLT (Iio i)) →
        (L ≤ pseudopower (k i) ↔ ρ ≤ Order.cof (Iio i))) := by
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hn : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  obtain ⟨A,hA,ha⟩ := h.club_above hm hd hu hg hc hb he
  obtain ⟨B,hB,hb'⟩ := h.club_below hd hu hg hc hb he
  refine ⟨_,hA.inter hn hB,fun i hi => ?_⟩
  obtain ⟨hl,hs,hp⟩ := ha i hi.1
  refine ⟨hl,hs,fun hex => ⟨?_,hp⟩⟩
  intro hhigh
  apply le_of_not_gt
  intro hlow
  obtain ⟨h₁,h₂⟩ := hb' i hi.2 hl hs hhigh hlow
  exact hex h₁ h₂

/-- At successor length, no point of the final club is excluded. -/
theorem PpCutoff.classification_succ {σ : Cardinal.{u}} (hs : ℵ₀ ≤ σ)
    {k : Point (Order.succ σ) → Cardinal.{u}} (h : PpCutoff L (Order.succ σ) ρ)
    (hm : L.IsSingular) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < L) (he : ∀ ξ < L, ∃ i, ξ < k i) :
    ∃ C : Set (Point (Order.succ σ)), IsClub C ∧
      ∀ i ∈ C, Order.IsSuccLimit i ∧ (k i).IsSingular ∧
        (L ≤ pseudopower (k i) ↔ ρ ≤ Order.cof (Iio i)) := by
  have hd := isRegular_succ hs
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hu := hs.trans_lt (Order.lt_succ _)
  have hn : Order.cof (Point (Order.succ σ)) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  obtain ⟨C,hC,hp⟩ := h.classification hm hd hu hg hc hb he
  have hlt : σ.ord < typeLT (Point (Order.succ σ)) := by
    rw [Ordinal.type_toType]
    exact Cardinal.ord_lt_ord.mpr (Order.lt_succ _)
  obtain ⟨y,hy⟩ := Ordinal.typein_surj _ hlt
  obtain ⟨t,ht⟩ := exists_gt y
  refine ⟨_,hC.inter hn (PcfProject.isClub_Ici t),fun i hi => ?_⟩
  obtain ⟨hl,hs',hh⟩ := hp i hi.1
  refine ⟨hl,hs',hh fun _ heq => ?_⟩
  have hb' : typein (α := Point (Order.succ σ)) (· < ·) i ≤ σ.ord :=
    heq.ge.trans (Cardinal.ord_le_ord.mpr
      ((Order.cof_le_cardinalMk _).trans (Order.lt_succ_iff.mp (initial_small i))))
  exact ((typein_lt_typein _).mpr (ht.trans_le hi.2)).not_ge (hb'.trans_eq hy.symm)

end InfinitaryCombinatorics.PCF
