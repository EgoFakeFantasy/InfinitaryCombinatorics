import InfinitaryCombinatorics.PCF.PpGeneratorTails
import InfinitaryCombinatorics.PCF.StrongSpectrum
import InfinitaryCombinatorics.PCF.Stationary

/-!
# The pseudopower club dichotomy

Gitik, Schindler and Shelah, Sh:805, Theorem 2.1. It suffices to
bound the spectra on a club of cuts. We do not assume the first
singular in the sequence exceeds the cofinality of the limit.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X : Type u} [LinearOrder X] {k : X → Cardinal.{u}}
  {δ κ : Cardinal.{u}}

/-- Order continuity at the nonzero limit indices, measured in
cardinals. This gives the strict supremum because k is increasing. -/
def ContinuousBelow (k : X → Cardinal.{u}) : Prop :=
  ∀ i, Order.IsSuccLimit i → ∀ ξ < k i, ∃ j < i, ξ < k j

/-- Only the upper bound from the star hypothesis at the given cut. -/
def StarPcfBound (k : X → Cardinal.{u}) (i : X) : Prop :=
  ∀ τ, OnSupport (fun j => Order.succ (k j)) (Iio i) τ → τ ≤ Order.succ (k i)

theorem ContinuousBelow.cof_le (h : ContinuousBelow k) (hg : StrictMono k)
    {i : X} (hi : Order.IsSuccLimit i) (hp : 0 < k i) :
    (k i).ord.cof ≤ #X := by
  refine FactorLimit.cof_le (a := k) ⟨hp,fun ξ hξ => ?_⟩
  obtain ⟨j,hj,hl⟩ := h _ hi _ hξ
  exact ⟨j,hl,hg hj⟩

theorem StarPcfBound.restrict {i : X} (h : StarPcfBound k i)
    (hm : ∀ j, (k j).IsSingular) {H : Set X} (hh : ∀ j ∈ H, #H < k j) (hi : i ∈ H) :
    StarPcfBound (fun j : H => k j.val) ⟨i,hi⟩ := by
  intro τ hw
  refine h _ ((onSupport_image_local (Subtype.val : H → X)
    (b := fun j => Order.succ (k j)) (fun j => isRegular_succ (hm j).aleph0_le)
    (Iio (⟨i,hi⟩ : H)) (fun j _ => (mk_set_le _).trans_lt
      ((hh j.val j.property).trans (Order.lt_succ _)))).mpr hw |>.mono ?_)
  rintro _ ⟨j,hj,rfl⟩
  exact hj

/-- A local saturation principle: if the minimal pseudopower occurs
stationarily often, then it recurs at every limit of a single stationary
subsequence at which the upper bound from (*) holds. -/
theorem pp_stationary_refinement (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    {k : Point δ → Cardinal.{u}} (hm : ∀ i, (k i).IsSingular)
    (hg : StrictMono k) (h : ContinuousBelow k) (hbig : ∃ i, δ < k i)
    (hs : PcfProject.Stationary {i | pseudopower (k i) = Order.succ (k i)}) :
    ∃ T : Set (Point δ), PcfProject.Stationary T ∧
      (∀ i ∈ T, pseudopower (k i) = Order.succ (k i)) ∧
      ∀ i ∈ StrictLimitPoints T, StarPcfBound k i →
        pseudopower (k i) = Order.succ (k i) := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨i₀,hi₀⟩ := hbig
  letI : Nonempty (Point δ) := ⟨i₀⟩
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  let H := Ici i₀ ∩ StrictLimitPoints (univ : Set (Point δ))
  have hc : IsClub H := IsClub.inter hcf (PcfProject.isClub_Ici _)
    (strictLimitPoints_isClub hcf (fun i => ⟨i,trivial,le_rfl⟩))
  have hh : #H ≤ δ := (mk_set_le _).trans_eq (mk_ord_toType _)
  have hl (i : H) : Order.IsSuccLimit i.val :=
    isSuccLimit_of_mem_strictLimitPoints_univ i.property.2
  have hu' (i : H) : δ < k i.val := hi₀.trans_le (hg.monotone i.property.1)
  obtain ⟨I,a,B,_,_,_,_,ht,hsub⟩ := pp_cut_table hu.le hh (fun i : H => hm i.val)
    hu' (fun i => (h.cof_le hg (hl i) (hm i.val).pos).trans_eq (mk_ord_toType _))
  let D := {i | pseudopower (k i) = Order.succ (k i)} ∩ H
  have hd' : PcfProject.Stationary D := stationary_inter_isClub hcf hs hc
  have witness (i : Point δ) : ∃ j, ∀ hi : i ∈ D, j < i ∧
      ∀ z, k j < a z → a z < k i → z ∈ B ⟨i,hi.2⟩ := by
    by_cases hi : i ∈ D
    · obtain ⟨ξ,hξ,hb⟩ := (ht ⟨i,hi.2⟩).mpr hi.1
      obtain ⟨j,hj,hξ'⟩ := h _ (hl ⟨i,hi.2⟩) _ hξ
      exact ⟨j,fun _ => ⟨hj,fun z hz => hb z (hξ'.trans hz)⟩⟩
    exact ⟨i,fun h => (hi h).elim⟩
  choose f hf using witness
  obtain ⟨β,T,hT,hstat,hβ⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
    hcf (smallInitialSegments_ord_toType_of_isRegular hd) hd' (f := f)
    (fun i hi => (hf i hi).1)
  refine ⟨T,hstat,fun _ hi => (hT hi).1,fun i hi hb => ?_⟩
  have hiH : i ∈ H := strictLimitPoints_subset_of_dirSupClosed hc.dirSupClosed
    (strictLimitPoints_mono (show T ⊆ H from fun _ ht => (hT ht).2) hi)
  let x : H := ⟨i,hiH⟩
  apply (ht x).mp
  obtain ⟨ξ,hξ,hinc⟩ := hsub x (Iio x) (hb.restrict hm
    (fun j hj => hh.trans_lt (hu' ⟨j,hj⟩)) hiH)
  obtain ⟨q,hq⟩ := hi.1
  obtain ⟨m,hm',_,hmi⟩ := hi.2 _ hq
  have hβi : β < i := ((hβ hm').symm.trans_lt (hf m (hT hm')).1).trans hmi
  refine ⟨k β,hg hβi,?_⟩
  intro z hl' hz
  obtain ⟨j,hj,hj'⟩ := h _ (hl x) _ (max_lt hξ hz)
  obtain ⟨l,ht',hjl,hli⟩ := hi.2 _ hj
  have hlt := hj'.trans (hg hjl)
  have hlow : k (f l) < a z := by rwa [hβ ht']
  exact hinc ⟨l,(hT ht').2⟩ hli ((le_max_left _ _).trans_lt hlt) (hg hli)
    ((hf l (hT ht')).2 z hlow ((le_max_right _ _).trans_lt hlt))

/-- Weakening the hypothesis to a club of upper bounds is harmless. -/
theorem pp_club_indices (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    {k : Point δ → Cardinal.{u}} (hm : ∀ i, (k i).IsSingular)
    (hg : StrictMono k) (h : ContinuousBelow k) (hbig : ∃ i, δ < k i)
    {D : Set (Point δ)} (hdc : IsClub D)
    (hb : ∀ i ∈ D, Order.IsSuccLimit i → StarPcfBound k i) :
    (∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, pseudopower (k i) = Order.succ (k i)) ∨
    (∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, Order.succ (k i) < pseudopower (k i)) := by
  let G := {i | pseudopower (k i) = Order.succ (k i)}
  by_cases hs : PcfProject.Stationary G
  · obtain ⟨T,ht,_,he⟩ := pp_stationary_refinement hd hu hm hg h hbig hs
    letI := Cardinal.noMaxOrder hd.aleph0_le
    letI : Nonempty (Point δ) := ⟨hbig.choose⟩
    have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
      ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
    have hc := strictLimitPoints_isClub hcf (PcfProject.stationary_isCofinal ht)
    refine Or.inl ⟨_,IsClub.inter hcf hdc hc,fun i hi => he i hi.2 (hb i hi.1 ?_)⟩
    exact isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ _) hi.2)
  obtain ⟨C,hc,hn⟩ := (not_stationary_iff_exists_club_avoids G).mp hs
  exact Or.inr ⟨C,hc,fun i hi => (ppAt_bounds (hm i) le_rfl).1.lt_of_ne (Ne.symm (hn i hi))⟩

/-- The club is a set of ordinals below κ, not an unbounded family
of cardinals or just a club in an auxiliary index order. -/
def CardinalClub (κ : Cardinal.{u}) (P : Cardinal.{u} → Prop) : Prop :=
  ∃ C : Set (Point κ), IsClub C ∧ ∀ x ∈ C,
    ∃ ν < κ, (Ordinal.ToType.mk.symm x).val = ν.ord ∧ ν.IsSingular ∧ P ν

/-- Transport a club of indices to a club of initial ordinals. -/
theorem ContinuousBelow.map_club [WellFoundedLT X] [Nonempty X]
    (h : ContinuousBelow k) (hg : StrictMono k)
    (hm : ∀ i, (k i).IsSingular) (hb : ∀ i, k i < κ)
    (ht : ∀ ξ < κ, ∃ i, ξ < k i) {C : Set X} (hc : IsClub C)
    {P : Cardinal.{u} → Prop} (hp : ∀ i ∈ C, P (k i)) : CardinalClub κ P := by
  let w (i : X) : Point κ := Ordinal.ToType.mk ⟨(k i).ord,ord_lt_ord.mpr (hb i)⟩
  have cmp (y : Point κ) (i : X) :
      y < w i ↔ (Ordinal.ToType.mk.symm y).val.card < k i := by
    rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
    simp only [w, OrderIso.symm_apply_apply]
    exact lt_ord
  have wn : Order.IsNormal w := by
    refine ⟨?_,?_⟩
    · intro i j hij
      apply (cmp _ _).mpr
      simpa only [w,OrderIso.symm_apply_apply,card_ord] using hg hij
    intro i hi z hz
    apply le_of_not_gt
    intro hz'
    obtain ⟨j,hj,hj'⟩ := h i hi _ ((cmp _ _).mp hz')
    exact ((cmp _ _).mpr hj').not_ge (hz (mem_image_of_mem _ hj))
  have wc : IsCofinal (range w) := by
    intro z
    obtain ⟨i,hi⟩ := ht _ (lt_ord.mp (show (Ordinal.ToType.mk.symm z).val < κ.ord from
      (Ordinal.ToType.mk.symm z).property))
    exact ⟨_,mem_range_self i,((cmp z i).mpr hi).le⟩
  refine ⟨_,isClub_image_of_isNormal_of_isCofinal wn wc hc,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨k i,hb i,by simp only [w,OrderIso.symm_apply_apply],hm i,hp i hi⟩

/-- Gitik–Schindler–Shelah, Theorem 2.1. The maximum is computed on
the *whole* proper initial segment. The conclusion uses the ordinary
pseudopower at the cofinality of each singular. -/
theorem star_pp_dichotomy (hk : κ.IsSingular) (hu : ℵ₀ < κ.ord.cof)
    {k : Point κ.ord.cof → Cardinal.{u}} (hg : StrictMono k)
    (h : ContinuousBelow k) (hm : ∀ i, (k i).IsSingular)
    (hb : ∀ i, k i < κ) (ht : ∀ ξ < κ, ∃ i, ξ < k i)
    (hstar : ∀ i, Order.IsSuccLimit i →
      IsGreatest {τ | Possible (fun j : Iio i => Order.succ (k j.val)) τ} (Order.succ (k i))) :
    CardinalClub κ (fun ν => pseudopower ν = Order.succ ν) ∨
      CardinalClub κ (fun ν => Order.succ ν < pseudopower ν) := by
  have hd := isRegular_cof (isSuccLimit_ord hk.aleph0_le)
  have hbig := ht _ hk.cof_ord_lt
  letI : Nonempty (Point κ.ord.cof) := ⟨hbig.choose⟩
  have hs (i) (_ : i ∈ (univ : Set (Point κ.ord.cof))) (hi : Order.IsSuccLimit i) :
      StarPcfBound k i := by
    intro τ hw
    exact (hstar i hi).2 ((possible_restrict_iff (a := fun j => Order.succ (k j))
      (fun j => isRegular_succ (hm j).aleph0_le) _).mpr hw)
  rcases pp_club_indices hd hu hm hg h hbig IsClub.univ hs with ⟨_,hc,he⟩ | ⟨_,hc,he⟩
  · exact Or.inl (h.map_club hg hm hb ht hc he)
  exact Or.inr (h.map_club hg hm hb ht hc he)

end InfinitaryCombinatorics.PCF
