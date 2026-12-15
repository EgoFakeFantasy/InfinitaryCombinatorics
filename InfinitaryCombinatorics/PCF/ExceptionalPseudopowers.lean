import InfinitaryCombinatorics.PCF.FiniteSelectors

/-!
# Exceptional pseudopowers and the spectrum of earlier selectors

Gitik–Schindler–Shelah (Sh:805), Theorem 2.6. The base of a represented
product is always its own cut, and all selectors use the entire earlier
part of the specified set. No model-theoretic or inner-model assumptions.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {δ κ : Cardinal.{u}}
  {k : Point δ → Cardinal.{u}} {D : Set (Point δ)}

/-- At each relevant cut, the upper bound is tested on all selectors
from the earlier regular intervals. Attainment is not needed. -/
def SelectorPcfBound (k : Point δ → Cardinal.{u}) (D : Set (Point δ)) (i : Point δ) : Prop :=
  ∀ f : ↥(D ∩ Iio i) → Cardinal.{u},
    (∀ j, (f j).IsRegular ∧ k j.val < f j ∧ f j ≤ pseudopower (k j.val)) →
    ∀ τ, Possible f τ → τ ≤ Order.succ (k i)

/-- The local contradiction. It is enough to have probes and bounds on
one stationary subset of D. The upper bound for row labels is only
required there. -/
theorem selector_obstruction [Nonempty I] (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hg : StrictMono k) (h : ContinuousBelow k) (hk : ∀ i, δ < k i)
    (hpp : ∀ i ∈ D, Order.succ (k i) < pseudopower (k i))
    (hsel : ∀ i ∈ D ∩ StrictLimitPoints D, SelectorPcfBound k D i)
    (hI : #I ≤ δ) (hr : ∀ z, (a z).IsRegular) (ha : ∀ z, Order.succ δ < a z)
    {V : Set (Point δ)} (hV : V ⊆ D) (hs : PcfProject.Stationary V)
    (hl : ∀ i ∈ V, Order.IsSuccLimit i) (hw : ∀ i ∈ V, PpProbe a (k i))
    (hb : ∀ i ∈ V, ∀ τ, OnSupport a {z | a z < k i} τ → τ ≤ pseudopower (k i)) :
    False := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  have he : #(Point δ) = δ := mk_ord_toType _
  let S (i) := {z | a z < k i}
  obtain ⟨X,b,L,hL⟩ := finite_pcf_rows hr S (isRegular_succ hu.le)
    ((aleph_one_le_iff.mpr hu).trans_lt (Order.lt_succ _)) (Order.lt_succ_iff.mpr hI)
    ha (hu.le.trans_eq he.symm) (he.trans_lt (Order.lt_succ _))
  obtain ⟨β,n,T,hT,hsT,hhigh⟩ := stationary_high_rows hd hu hg h hk hs hl
    hL.regular hL.finite
  have hTD : T ⊆ D := hT.trans hV
  obtain ⟨i,hi,hacc⟩ := stationary_meets_club hsT
    (strictLimitPoints_isClub hcf (PcfProject.stationary_isCofinal hsT))
  have hi' := hTD hi
  have hb' := (hhigh _ hi).1
  let W := T ∩ Iio i
  let A := ⋃ r ∈ W, {x ∈ L r | k r < b x}
  have hA : A ⊆ ⋃ r, L r := iUnion₂_subset fun r _ =>
    (sep_subset _ _).trans (subset_iUnion L r)
  have hδ : #(⋃ r, L r) ≤ δ :=
    union_size hu.le he.le fun r => (lt_aleph0_iff_set_finite.mpr (hL.finite r)).le.trans hu.le
  have bound : ∀ ν, Possible (fun x : A => b x.val) ν → ν ≤ Order.succ (k i) :=
    finite_selector_bound (L := L) (k := k) (n := n) W (D ∩ Iio i)
      (fun _ hr => ⟨hTD hr.1,hr.2⟩) hL.regular hδ hk hu.le
      (fun r hr => (hpp r hr.1).le) (fun r hr => (hhigh r hr.1).2.1)
      (fun r hr x hx => hb r (hT hr.1) _ (hL.localLabel r x hx))
      (hsel i ⟨hi',strictLimitPoints_mono hTD hacc⟩)
  have witness := hw i (hT hi) (hpp i hi') _ (hg hb')
  obtain ⟨ν,hν,hv⟩ := hL.transfer A hA _ _ witness (fun z hz => by
    obtain ⟨j,hj,hzj⟩ := h i (hl i (hT hi)) _ hz.2
    obtain ⟨l,hlT,hjl,hli⟩ := hacc.2 j hj
    exact ⟨l,hzj.trans (hg hjl),fun x hx hzx =>
      mem_iUnion₂.mpr ⟨l,⟨hlT,hli⟩,hx,(hhigh l hlT).2.2 x hx (hz.1.trans_le hzx)⟩⟩)
  exact (Order.lt_succ _).not_ge (hν.trans (bound ν hv))

/-- Only the lower singulars of cofinality at most cf κ need be
tested. The maximum assumption of the paper is relaxed to an upper
bound, and the threshold ξ₀ need only be strictly below κ. -/
theorem exceptional_pp_nonstationary (hκ : κ.IsSingular) (hu : ℵ₀ < κ.ord.cof)
    {k : Point κ.ord.cof → Cardinal.{u}} {D : Set (Point κ.ord.cof)}
    (hg : StrictMono k) (h : ContinuousBelow k) (hk : ∀ i, κ.ord.cof < k i)
    (hb : ∀ i, k i < κ) (ht : ∀ η < κ, ∃ i, η < k i)
    {ξ₀ : Cardinal.{u}} (hξ₀ : ξ₀ < κ)
    (hpp : ∀ η, ξ₀ < η → η < κ → η.IsSingular → η.ord.cof ≤ κ.ord.cof →
      pseudopower η < κ)
    (hbig : ∀ i ∈ D, Order.succ (k i) < pseudopower (k i))
    (hsel : ∀ i ∈ D ∩ StrictLimitPoints D, SelectorPcfBound k D i) :
    ¬ PcfProject.Stationary D := by
  classical
  intro hs
  let δ := κ.ord.cof
  have hd := isRegular_cof (isSuccLimit_ord hκ.aleph0_le)
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  let ξ := max (Order.succ δ) ξ₀
  have hx : ξ < κ := max_lt (hκ.isSuccLimit.succ_lt hκ.cof_ord_lt) hξ₀
  obtain ⟨j,hj⟩ := ht ξ hx
  let H := Ici j ∩ StrictLimitPoints (univ : Set (Point δ))
  have hC : IsClub H := IsClub.inter hcf (PcfProject.isClub_Ici _)
    (strictLimitPoints_isClub hcf (fun i => ⟨i,trivial,le_rfl⟩))
  let E := D ∩ H
  have hsE : PcfProject.Stationary E := stationary_inter_isClub hcf hs hC
  have hlim (i : E) := isSuccLimit_of_mem_strictLimitPoints_univ i.property.2.2
  obtain ⟨I,a,_,hi,hr,ha,_,hw⟩ := simultaneous_pp_probes hu.le
    ((mk_set_le E).trans_eq (mk_ord_toType δ)) (k := fun i : E => k i.val)
    (fun i => h.singular hg (hlim i) hu (hk _)) (fun i => hk _)
    (fun i => (h.cof_le hg (hlim i) (aleph0_pos.trans (hu.trans (hk _)))).trans_eq
      (mk_ord_toType _))
  let J := {z | ξ < a z}
  let b (z : J) := a z.val
  have hJ : #J ≤ δ := (mk_set_le _).trans hi
  have hw' (i : E) : PpProbe b (k i.val) :=
    (hw i).above hr (fun z => hi.trans_lt (ha z)) (hj.trans_le (hg.monotone i.property.2.1))
  haveI : Nonempty J := by
    obtain ⟨i,hiE⟩ := PcfProject.stationary_nonempty hsE
    obtain ⟨U,_,hn,_⟩ := hw' ⟨i,hiE⟩ (hbig i hiE.1) _ (hk i)
    by_contra he
    exact hn (U.subset_small U.empty_small (fun z _ => (he ⟨z⟩).elim))
  obtain ⟨C,hC',hcut⟩ := pcf_pp_club hd hu rfl hg h hk hb ht (le_max_left _ _) hx
    (fun η hη => hpp η ((le_max_right _ _).trans_lt hη)) hJ
    (fun z : J => hr z.val) (fun z => z.property)
  exact selector_obstruction hd hu hg h hk hbig hsel hJ (fun z => hr z.val)
    (fun z => (le_max_left _ _).trans_lt z.property)
    (V := E ∩ C) (fun _ hi => hi.1.1) (stationary_inter_isClub hcf hsE hC')
    (fun i hi => hlim ⟨i,hi.1⟩) (fun i hi => hw' ⟨i,hi.1⟩)
    (fun i hi => hcut i hi.2 (hlim ⟨i,hi.1⟩))


/-- Theorem 2.6 of Gitik–Schindler–Shelah. The hypothesis is a
maximum over a *set* of regular cardinals. For each selector one may
use any repetition-free enumeration of its image, of any index type
in the original universe. Throughout, pp at lower bases is tested
only where it is defined, namely at singular cardinals. -/
theorem gitik_schindler_shelah_2_6 (hκ : κ.IsSingular) (hu : ℵ₀ < κ.ord.cof)
    {k : Point κ.ord.cof → Cardinal.{u}} {D : Set (Point κ.ord.cof)}
    (hg : StrictMono k) (h : ContinuousBelow k) (hk : ∀ i, κ.ord.cof < k i)
    (hb : ∀ i, k i < κ) (ht : ∀ η < κ, ∃ i, η < k i)
    {ξ₀ : Cardinal.{u}} (hξ₀ : ξ₀ < κ)
    (hpp : ∀ η, ξ₀ < η → η < κ → η.IsSingular → pseudopower η < κ)
    (hbig : ∀ i ∈ D, Order.succ (k i) < pseudopower (k i))
    (hsel : ∀ i ∈ D ∩ StrictLimitPoints D,
      ∀ f : ↥(D ∩ Iio i) → Cardinal.{u},
        (∀ j, (f j).IsRegular ∧ k j.val < f j ∧ f j ≤ pseudopower (k j.val)) →
        ∃ (X : Type u) (b : X → Cardinal.{u}), Function.Injective b ∧ range b = range f ∧
          IsGreatest {τ | Possible b τ} (Order.succ (k i))) :
    ¬ PcfProject.Stationary D := by
  refine exceptional_pp_nonstationary hκ hu hg h hk hb ht hξ₀
    (fun η he hm hn _ => hpp η he hm hn) hbig ?_
  intro i hi f hf τ hw
  obtain ⟨X,b,_,he,hmax⟩ := hsel i hi f hf
  have hr (x : X) : (b x).IsRegular ∧ κ.ord.cof < b x := by
    obtain ⟨j,hj⟩ := (show b x ∈ range f from he ▸ mem_range_self x)
    rw [← hj]
    exact ⟨(hf j).1,(hk _).trans (hf j).2.1⟩
  choose p hp using fun j => (show f j ∈ range b from he.symm ▸ mem_range_self j)
  apply hmax.2
  have hv := (completePossible_aleph0_iff (fun j => (hf j).1)).mpr hw
  exact (hv.map p (fun j => (hp j).symm) (fun x => (hr x).1) (fun x =>
    (((mk_subtype_le _).trans (mk_set_le _)).trans_eq (mk_ord_toType _)).trans_lt
      (hr x).2)).possible (fun x => (hr x).1)

end InfinitaryCombinatorics.PCF
