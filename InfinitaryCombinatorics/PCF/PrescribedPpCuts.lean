import InfinitaryCombinatorics.PCF.CutPseudopowers
import InfinitaryCombinatorics.PCF.BoundedPcfCuts

/-!
# Testing pseudopower closure on a prescribed continuous sequence

A club refinement of Shelah, Sh:E12, 6.13. Neither the sequence nor
its isolated terms may be replaced: we work on the original indices.
The closure failure is exactly equivalent to the mixed-width lower
bound on a club. The converse tests the same club at countable
cofinality. At width ω this detects ordinary pseudopowers.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {L θ δ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

/-- Exact cofinality of the limit of a strictly increasing family
of cardinals. No continuity below the limit is needed. -/
theorem cof_ord_of_cardinal_sequence {X : Type u} [LinearOrder X] {c : X → Cardinal.{u}}
    (hg : StrictMono c) (hb : ∀ i, c i < L) (he : ∀ ξ < L, ∃ i, ξ < c i) :
    L.ord.cof = Order.cof X := by
  let w (i : X) : Point L := Ordinal.ToType.mk ⟨(c i).ord,ord_lt_ord.mpr (hb i)⟩
  have hs : StrictMono w := by
    intro x y hxy
    rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
    simpa only [w,OrderIso.symm_apply_apply] using! ord_lt_ord.mpr (hg hxy)
  have hw : IsCofinal (range w) := by
    intro y
    obtain ⟨x,hx⟩ := he _ (lt_ord.mp (show (Ordinal.ToType.mk.symm y).val < L.ord from
      (Ordinal.ToType.mk.symm y).property))
    refine ⟨w x,mem_range_self x,le_of_lt ?_⟩
    rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
    simpa only [w,OrderIso.symm_apply_apply] using! lt_ord.mpr hx
  exact (Ordinal.cof_toType _).symm.trans (Order.cof_congr_of_strictMono hs hw).symm

/-- At nonzero limit indices both cofinalities agree, not merely
their cardinal upper bounds. -/
theorem ContinuousBelow.cof_eq_at (hc : ContinuousBelow k) (hg : StrictMono k)
    {i : Point δ} (hi : Order.IsSuccLimit i) :
    (k i).ord.cof = Order.cof (Iio i) := by
  refine cof_ord_of_cardinal_sequence (c := fun j : Iio i => k j.val)
    (fun _ _ h => hg h) (fun j => hg j.property) ?_
  intro ξ hξ
  obtain ⟨j,hj,hh⟩ := hc i hi ξ hξ
  exact ⟨⟨j,hj⟩,hh⟩

/-- Accumulation at *prescribed* cuts. The high-base class need only
be unbounded. Intersecting it with the range of k is not required. -/
theorem ContinuousBelow.club_accumulation (hc : ContinuousBelow k)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hg : StrictMono k)
    (hb : ∀ i, k i < L) (he : ∀ ξ < L, ∃ i, ξ < k i)
    {P : Cardinal.{u} → Prop} (hP : ∀ ξ < L, ∃ η < L, ξ < η ∧ P η) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, Order.IsSuccLimit i ∧
      ∀ ξ < k i, ∃ η < k i, ξ < η ∧ P η := by
  classical
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hn : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  choose b hl hs hp using fun i => hP (k i) (hb i)
  choose f hf using fun i => he _ (hl i)
  have hD := diagonalClubHypothesis_of_small_initial_segments hn
    (smallInitialSegments_ord_toType_of_isRegular hd) (fun i => Ici (f i)) (fun _ => PcfProject.isClub_Ici _)
  have hL := strictLimitPoints_isClub hn (show IsCofinal (univ : Set (Point δ)) from
    fun i => ⟨i,mem_univ _,le_rfl⟩)
  refine ⟨_,hD.inter hn hL,fun i hi => ?_⟩
  have hi' := isSuccLimit_of_mem_strictLimitPoints_univ hi.2
  refine ⟨hi',fun ξ hξ => ?_⟩
  obtain ⟨j,hj,hξj⟩ := hc i hi' _ hξ
  exact ⟨b j,(hf j).trans_le (hg.monotone (hi.1 j hj)),hξj.trans (hs j),hp j⟩

/-- For each prescribed normal cofinal k, failure of eventual closure
at inclusive width θ is equivalent to a club of lower bounds with
width θ + cf(k i). This works both above and below cf L. -/
theorem not_closed_iff_club_pp (hm : L.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < L) (he : ∀ ξ < L, ∃ i, ξ < k i)
    (hθ : ℵ₀ ≤ θ) (ht : θ < L) :
    ¬ EventuallyGammaClosed L (Order.succ θ) ℵ₀ ↔
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, Order.IsSuccLimit i ∧ (k i).IsSingular ∧
      L ≤ ppAt (k i) (θ + (k i).ord.cof) := by
  classical
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hn : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  constructor
  · intro hncl
    let P (η : Cardinal.{u}) := θ < η ∧ η.IsSingular ∧ η.ord.cof ≤ θ ∧ L ≤ ppAt η θ
    have hP : ∀ ξ < L, ∃ η < L, ξ < η ∧ P η := by
      intro ξ hξ
      obtain ⟨η,hs,_,ho,hl,hh,_,hp⟩ := exists_gammaClosedBeyond hncl (isRegular_succ hθ)
        (hm.isSuccLimit.succ_lt (max_lt hξ ht)) (Order.succ_le_succ (le_max_right _ _))
      have hη := (Order.lt_succ_of_le (le_max_right ξ θ)).trans hl
      exact ⟨η,hh,(Order.lt_succ_of_le (le_max_left _ _)).trans hl,hη,hs,
        Order.lt_succ_iff.mp ho,hp.trans_eq (ppGammaStrict_aleph0 hs hη)⟩
    obtain ⟨C,hC,h⟩ := hc.club_accumulation hd hu hg hb he hP
    have hδ := (cof_ord_of_cardinal_sequence hg hb he).trans ((Ordinal.cof_toType _).trans hd.cof_ord)
    obtain ⟨z,hz⟩ := he _ (max_lt ht (hδ.symm.trans_lt hm.cof_ord_lt))
    refine ⟨_,hC.inter hn (PcfProject.isClub_Ici z),fun i hi => ?_⟩
    have hi' := (h i hi.1).1
    obtain ⟨hlo,hbig⟩ := max_lt_iff.mp (hz.trans_le (hg.monotone hi.2))
    have hsing := hc.singular hg hi' hu hbig
    rw [add_eq_max hθ]
    refine ⟨hi',hsing,ppAt_limit_lower hsing (hb i) hm.isSuccLimit
      (max_lt hlo hsing.cof_ord_lt) (le_max_right _ _) ?_⟩
    intro ξ hξ
    obtain ⟨η,hη,hξη,hθη,hs,hco,hp⟩ := (h i hi.1).2 (max ξ (k i).ord.cof)
      (max_lt hξ hsing.cof_ord_lt)
    exact ⟨η,hη,(le_max_left _ _).trans_lt hξη,hs,
      max_lt hθη ((le_max_right _ _).trans_lt hξη),hp.trans (ppAt_mono hs hco (le_max_left _ _))⟩
  rintro ⟨C,hC,h⟩ ⟨ξ,hξ,hcl⟩
  obtain ⟨z,hz⟩ := he _ (max_lt ht hξ)
  have hD := hC.inter hn (PcfProject.isClub_Ici z)
  obtain ⟨i,hi,hlim⟩ := club_cof_point isRegular_aleph0 hd hu hD
  have hm' := strictLimitPoints_subset_of_dirSupClosed hD.dirSupClosed hlim
  obtain ⟨hs,hsing,hp⟩ := h i hm'.1
  have hco := (hc.cof_eq_at hg hs).le.trans (hi.le.trans hθ)
  rw [add_eq_max hθ,max_eq_left hco] at hp
  have hb' := max_lt_iff.mp (hz.trans_le (hg.monotone hm'.2))
  exact hp.not_gt ((ppGammaStrict_aleph0 hsing hb'.1).symm.trans_lt
    (hcl _ hb'.2 (hb i) hsing (isRegular_cof (isSuccLimit_ord hsing.aleph0_le)).aleph0_le
      (Order.lt_succ_iff.mpr hco)))

end InfinitaryCombinatorics.PCF
