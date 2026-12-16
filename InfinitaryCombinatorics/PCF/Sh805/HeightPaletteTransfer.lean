import InfinitaryCombinatorics.PCF.Sh805.ThresholdArrival

/-!
# The strict limit of the actual rows along a prescribed free height law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- The limiting cardinal belongs to this law, not a further
subsequence selected independently of it. -/
structure DirectedHeightCut (c : ℕ → Cardinal.{u}) (L : Ideal (ULift.{u} ℕ))
    (χ : Cardinal.{u}) : Prop where
  below : L.Eventually fun n => c (n.down+1) < χ
  above : ∀ ξ < χ, L.Eventually fun n => ξ < c (n.down+1)

theorem FirstGapLadder.directed_cut (p : FirstGapLadder k μ S i t a e c)
    (hl : FreeHeights L) (hb : L.Eventually fun n => c (n.down+1) < μ) :
    ∃ χ ≤ μ, DirectedHeightCut c L χ := by
  let A := {ξ | L.Eventually fun n => c (n.down+1) < ξ}
  obtain ⟨χ,hχ,hmin⟩ := Cardinal.lt_wf.has_min A ⟨μ,hb⟩
  have hm : χ ≤ μ := le_of_not_gt (hmin μ hb)
  refine ⟨χ,hm,hχ,fun ξ hξ => ?_⟩
  have hne : L.Eventually fun n => ¬ c (n.down+1) < ξ :=
    (hl.ultra.eventually_or_eventually_not _).resolve_left fun hn => hmin ξ hn hξ
  obtain ⟨b,hb'⟩ := p.avoid_label ξ
  exact L.eventually_mono (L.eventually_and (L.eventually_and hne hb) (hl.tail b))
    fun n hn => (le_of_not_gt hn.1.1).lt_of_ne (hb' n.down hn.2 hn.1.2).symm

theorem DirectedHeightCut.slice (r : DirectedHeightCut c L χ)
    (hl : FreeHeights L) (ξ : Cardinal.{u}) (hξ : ξ < χ) :
    IsCofinal {n ∈ (univ : Set ℕ) | ξ < c (n+1) ∧ c (n+1) < χ} := by
  intro b
  by_contra hn
  exact hl.ultra.1.not_eventually_false (L.eventually_mono
    (L.eventually_and (hl.tail b) (L.eventually_and (r.above ξ hξ) r.below))
    fun n hh => hn ⟨n.down,⟨trivial,hh.2⟩,hh.1⟩)

theorem DirectedHeightCut.base (r : DirectedHeightCut c L χ)
    (hl : FreeHeights L) (p : FirstGapLadder k μ S i t a e c) : k t < χ := by
  by_contra hn
  exact hl.ultra.1.not_eventually_false (L.eventually_mono r.below
    fun n hh => hn (((lt_finStep_succ _ _).trans_le (p.lower n.down)).trans hh))

end InfinitaryCombinatorics.PCF

/-!
# Representing the prescribed reading at its own directed cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- The representation is restricted from this very law to the
sites strictly below its limit, preserving both the tails and ν. -/
theorem DirectedHeightCut.accumulation (r : DirectedHeightCut c L χ)
    (hl : FreeHeights L) (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (ht : HasTrueCofinality
      (frame (fun n : ULift.{u} ℕ => c (n.down+1)) L) (length ν)) :
    ReceiverAccumulation c ν χ univ := by
  let b (n : ULift.{u} ℕ) := c (n.down+1)
  have hr : ∀ n, (b n).IsRegular := p.late_regular h
  have hp : ∀ n, #(ULift.{u} ℕ) < b n := p.late_width h
  have hv := true_length_regular hr hl.ultra.1 ht
  have hf : FactorLimit b χ := by
    refine ⟨aleph0_pos.trans_le ((h.aleph t).trans (r.base hl p).le),fun ξ hξ => ?_⟩
    obtain ⟨n,hn,_⟩ := r.slice hl ξ hξ 0
    exact ⟨⟨n⟩,hn.2⟩
  have hm := hf.singular hr hp
  have hsize : #(ULift.{u} ℕ) = ℵ₀ := by simp
  have hc : χ.ord.cof = ℵ₀ := le_antisymm (hf.cof_le.trans_eq hsize)
    (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  let T := {n | b n < χ}
  let K := L.restrictAlong (Subtype.val : T → ULift.{u} ℕ)
  have hk : K.IsProper := by
    intro hh
    exact (hl.ultra.small_iff_not_eventually (· ∈ T)).mp
      (L.subset_small hh fun n hn => ⟨⟨n,hn⟩,rfl,trivial⟩) r.below
  obtain ⟨s⟩ := strict_scale_of_tcf hr ht hv
  obtain ⟨w⟩ := strict_restrict hr s T
  have hg : GammaRepresentable χ (Order.succ ℵ₀) ℵ₀ ν := by
    refine GammaRepresentable.of_product hm
      (Order.succ_le_iff.mpr (hsize.symm.trans_lt (hf.size hp).2))
      (Order.lt_succ_iff.mpr ((mk_set_le T).trans_eq hsize))
      (fun n : T => hr n.val) (fun n => n.property) hk (complete_aleph0 _) ?_
      hv (tcf_of_scale _ hv (w.toScale hk))
    intro ξ hξ
    apply L.subset_small (r.above ξ hξ)
    rintro _ ⟨n,rfl,hn⟩
    exact hn
  have hw := hg.represented
  refine ⟨hm,hc,Order.succ_le_iff.mp hw.bounds.1,hw,?_,r.slice hl⟩
  rw [pseudopower,hc]
  exact le_csSup (s := {ρ | Represented χ ℵ₀ ρ})
    ⟨χ ^ ℵ₀,fun _ hw' => (Represented.bounds hw').2⟩ hw

end InfinitaryCombinatorics.PCF

/-!
# The support of a nonconstant block limit converges to one original cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- A finite-successor address is unique because both the original
enumeration and each fixed finite shift are strictly increasing. -/
theorem LandsAt.unique (hy : LandsAt k t a c ν d)
    (hz : LandsAt k t a c σ d) (hg : StrictMono k) : ν = σ := by
  obtain ⟨l,_,hl,hν⟩ := hy
  obtain ⟨r,_,hr,hσ⟩ := hz
  have eq : l = r := hg.injective ((finStep_strictMono_base (a+d+1)).injective
    (hl.symm.trans hr))
  subst r
  exact hν.symm.trans hσ

theorem DirectedHeightCut.single_block (r : DirectedHeightCut c L χ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (ha : ReceiverAccumulation c ν χ univ) (hy : χ < μ)
    (hn : ¬ ∀ ξ < χ, omegaStep ξ < χ) :
    L.Eventually fun n => LandsAt k t a c ν n.down := by
  push Not at hn
  obtain ⟨ξ,hξ,hχ⟩ := hn
  apply L.eventually_mono (L.eventually_and (r.above _ hξ) r.below)
  intro n hh
  obtain ⟨s,hs,he⟩ := p.address n.down (hh.2.trans hy)
  have hξ' := (hh.1.trans_eq he).trans (finStep_lt_omegaStep _ _)
  have hbase := (lt_finStep_succ _ _).trans (he.symm.trans_lt hh.2)
  have ho := le_antisymm (omegaStep_le hbase ha.singular)
    (hχ.trans (omegaStep_le hξ' (omegaStep_singular (h.aleph s))))
  exact ⟨s,hs,he,le_antisymm (Order.succ_le_of_lt (ho.trans_lt ha.smaller))
    (ha.bound.trans_eq ((congrArg pseudopower ho.symm).trans (h.vertical s)))⟩

theorem DirectedHeightCut.addresses (r : DirectedHeightCut c L χ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hy : χ < μ) (hc : ∀ ξ < χ, omegaStep ξ < χ)
    (j : Point δ) (hj : k j < χ) :
    L.Eventually fun n => ∃ s ≥ t, j < s ∧ k s < χ ∧
      c (n.down+1) = finStep (k s) (a+n.down+1) ∧ omegaStep (k s) < χ := by
  apply L.eventually_mono (L.eventually_and (r.above _ (hc _ hj)) r.below)
  intro n hh
  obtain ⟨s,hs,he⟩ := p.address n.down (hh.2.trans hy)
  have hω := (hh.1.trans_eq he).trans (finStep_lt_omegaStep _ _)
  have hk := (lt_finStep_succ _ _).trans (he.symm.trans_lt hh.2)
  exact ⟨s,hs,lt_of_not_ge fun hn => hω.not_ge (omegaStep_monotone
    (h.strict.monotone hn)),hk,he,hc _ hk⟩

end InfinitaryCombinatorics.PCF

/-!
# Re-entry and cofinality of the actual address function on the unchanged law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

structure ReentryLaw (k : Point δ → Cardinal.{u}) (t q : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) (ν : Cardinal.{u}) (L : Ideal (ULift.{u} ℕ)) : Prop extends
    ReceiverReentry k t q a c ν univ where
  directed : DirectedHeightCut c L (k q)
  approach : ∀ j < q, L.Eventually fun n => ∃ s ≥ t, j < s ∧ s < q ∧
    c (n.down+1) = finStep (k s) (a+n.down+1) ∧ omegaStep (k s) < k q

theorem DirectedHeightCut.reenters (r : DirectedHeightCut c L χ)
    (hl : FreeHeights L) (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (ha : ReceiverAccumulation c ν χ univ) (hy : χ < μ)
    (hc : ∀ ξ < χ, omegaStep ξ < χ) : ∃ q, ReentryLaw k t q a c ν L := by
  obtain ⟨l,hk⟩ := he χ hy
  obtain ⟨q,hq,hmin⟩ := wellFounded_lt.has_min {j | χ ≤ k j} ⟨l,hk.le⟩
  have hq' : χ ≤ k q := hq
  have hbase := r.base hl p
  have ht := h.strict.lt_iff_lt.mp (hbase.trans_le hq')
  have hu (j : Point δ) (hj : j < q) :
      L.Eventually fun n => ∃ s ≥ t, j < s ∧ s < q ∧
        c (n.down+1) = finStep (k s) (a+n.down+1) ∧ omegaStep (k s) < χ := by
    apply L.eventually_mono (r.addresses p h hy hc j (lt_of_not_ge fun hn => hmin j hn hj))
    rintro n ⟨s,hs,hl',hs',hh⟩
    exact ⟨s,hs,hl',h.strict.lt_iff_lt.mp (hs'.trans_le hq'),hh⟩
  have hlim : Order.IsSuccLimit q := by
    apply isSuccLimit_of_mem_strictLimitPoints_univ
    refine ⟨⟨_,ht⟩,fun j hj => ?_⟩
    by_contra hn
    apply hl.ultra.1.not_eventually_false
    apply L.eventually_mono (hu j hj)
    rintro _ ⟨s,_,hs,hs',_⟩
    exact hn ⟨s,trivial,hs,hs'⟩
  have hχ : χ = k q := by
    refine le_antisymm hq' (le_of_not_gt fun hn => ?_)
    obtain ⟨j,hj,hj'⟩ := h.continuous q hlim χ hn
    exact hmin j hj'.le hj
  have hstep (m : ℕ) : omegaStep^[m] (k t) < χ := by
    induction m with
    | zero => exact hbase
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hc _ ih
  subst χ
  refine ⟨q,⟨ht,hlim,(h.continuous.cof_eq_at h.strict hlim).symm.trans ha.countable,
    ciSup_le (fun m => (hstep m).le),hc,ha,?_⟩,r,hu⟩
  intro j hj b
  by_contra hn
  exact hl.ultra.1.not_eventually_false (L.eventually_mono
    (L.eventually_and (hl.tail b) (hu j hj))
    fun n h' => hn ⟨n.down,⟨trivial,h'.2⟩,h'.1⟩)

end InfinitaryCombinatorics.PCF

/-!
# Three cases for each actual free horizontal reading
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- This test concerns all heights and all free laws, not just the
subtrace attaining the least value. -/
theorem FirstGapLadder.law_cases (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hl : FreeHeights L) (ht : HasTrueCofinality
      (frame (fun n : ULift.{u} ℕ => c (n.down+1)) L) (length ν)) :
    (L.Eventually fun n => LandsAt k t a c ν n.down) ∨
      (∃ q, ReentryLaw k t q a c ν L) ∨
      (μ < ν ∧ L.Eventually fun n => μ < c (n.down+1) ∧ c (n.down+1) ≤ ν) := by
  rcases hl.ultra.eventually_or_eventually_not (fun n => c (n.down+1) < μ) with hb|hb
  · obtain ⟨χ,hχ,r⟩ := p.directed_cut hl hb
    have ha := r.accumulation hl p h ht
    have hδ := (cof_ord_of_cardinal_sequence h.strict h.below he).trans
      ((Ordinal.cof_toType _).trans hd.cof_ord)
    have hy : χ < μ := hχ.lt_of_ne fun h' => h.uncountable.ne
      (ha.countable.symm.trans ((congrArg (fun ξ : Cardinal.{u} => ξ.ord.cof) h').trans hδ))
    by_cases hc : ∀ ξ < χ, omegaStep ξ < χ
    · exact Or.inr (Or.inl (r.reenters hl p h he ha hy hc))
    exact Or.inl (r.single_block p h ha hy hc)
  have hr := p.late_regular h
  have hp := p.late_width h
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  have hm := (hl.ultra.small_or_compl_small _).resolve_left
    (ultra_generator hr hp (hB.generates ν) hl.ultra ht)
  have hv : L.Eventually fun n => μ < c (n.down+1) ∧ c (n.down+1) ≤ ν := by
    apply L.eventually_mono (L.eventually_and hb (show L.Eventually (· ∈ (B ν)) from hm))
    intro n hn
    exact ⟨(le_of_not_gt hn.1).lt_of_ne (fun h' =>
      h.singular.not_isRegular (h'.symm ▸ hr n)),(hB.generates ν).le hr hn.2⟩
  refine Or.inr (Or.inr ⟨?_,hv⟩)
  by_contra hn
  exact hl.ultra.1.not_eventually_false (L.eventually_mono hv fun _ hh => hn (hh.1.trans_le hh.2))

end InfinitaryCombinatorics.PCF

/-!
# A precise large-gap obstruction to decoding every height law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

def DecodedHeights (k : Point δ → Cardinal.{u}) (t : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) : Prop :=
  ∀ L : Ideal (ULift.{u} ℕ), FreeHeights L → ∀ ν,
    HasTrueCofinality (frame (fun n : ULift.{u} ℕ => c (n.down+1)) L) (length ν) →
      L.Eventually fun n => LandsAt k t a c ν n.down

def OuterReentry (k : Point δ → Cardinal.{u}) (t : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) : Prop :=
  ∃ L : Ideal (ULift.{u} ℕ), FreeHeights L ∧ ∃ ν, σ ≤ ν ∧ ν ≤ c 0 ∧
    HasTrueCofinality (frame (fun n : ULift.{u} ℕ => c (n.down+1)) L) (length ν) ∧
      ∃ q, ReentryLaw k t q a c ν L

theorem RowThreshold.decodes (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j) :
    DecodedHeights k t a c ∨ OuterReentry k t a c σ ∨
      (μ < c 0 ∧ IsCofinal {n | μ < c (n+1)}) := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  unfold DecodedHeights at hn
  push Not at hn
  obtain ⟨D,hD,ν,ht,hb⟩ := hn
  have hv : ν ∈ lateValues c := ⟨D,hD,ht⟩
  have hν := z.upper _ hv
  rcases (p.law_cases h hd he hD ht).resolve_left hb with hq|⟨hi,hh⟩
  · exact Or.inl ⟨D,hD,ν,z.least.2 hv,hν,ht,hq⟩
  refine Or.inr ⟨hi.trans_le hν,fun b => ?_⟩
  by_contra hb'
  exact hD.ultra.1.not_eventually_false (D.eventually_mono
    (D.eventually_and (hD.tail b) hh) fun n hh' => hb' ⟨n.down,hh'.2.1,hh'.1⟩)

theorem RowThreshold.decode_square (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hb : c 0 ≤ omegaSquareStep (k t)) : DecodedHeights k t a c := by
  rcases z.decodes p h hd he with hg|⟨_,_,_,_,hu,_,_,hq⟩|⟨hx,_⟩
  · exact hg
  · exact (hq.accumulation.smaller.not_ge (hu.trans (hb.trans hq.jump))).elim
  have hδ := (cof_ord_of_cardinal_sequence h.strict h.below he).trans
    ((Ordinal.cof_toType _).trans hd.cof_ord)
  obtain ⟨m,hm⟩ := squareCode_of_regular (h.aleph t) (p.toStationRowLadder.regular_over h 0).1
    ((base_lt_horizontalRow k 0 t).trans_le p.large) hb
  exact (hx.not_ge ((hm.trans_lt (squareCode_below (h.aleph t) (h.below t) h.singular
    (h.uncountable.trans_eq hδ.symm) m)).le)).elim

end InfinitaryCombinatorics.PCF

/-!
# Compactness forces finitely many actual terminal labels on the full height axis
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

theorem DecodedHeights.cover (d : DecodedHeights k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    ∃ P : Finset (lateValues c), ∃ b, ∀ n ≥ b,
      ∃ ν ∈ P, LandsAt k t a c ν.val n := by
  let J := heightFr.{u} univ
  let Q (v : lateValues c) (n : ULift.{u} ℕ) := LandsAt k t a c v.val n.down
  have hex : ∃ P : Finset (lateValues c), J.Eventually (finitePredicateUnion Q P) := by
    by_contra hn
    have hp (P : Finset (lateValues c)) : (J.extendBy (finitePredicateUnion Q P)).IsProper := by
      rw [Ideal.extendBy_isProper_iff_not_eventually]
      exact fun hh => hn ⟨P,hh⟩
    obtain ⟨D,hd,he,hb⟩ := exists_ultrafilterDual_ideal_avoiding_eventual_family J Q hp
    have hf := freeHeights_of_extends hd he
    obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (p.late_regular h) hd
    exact hb ⟨ν,D,hf,ht⟩ (d D hf ν ht)
  obtain ⟨P,b,hb⟩ := hex
  exact ⟨P,b,fun n hn => not_not.mp (hb n hn trivial)⟩

theorem DecodedHeights.hits (d : DecodedHeights k t a c) (hv : ν ∈ lateValues c) :
    IsCofinal {n | LandsAt k t a c ν n} := by
  obtain ⟨L,hl,ht⟩ := hv
  intro b
  by_contra hn
  exact hl.ultra.1.not_eventually_false (L.eventually_mono
    (L.eventually_and (hl.tail b) (d L hl _ ht)) fun n hh => hn ⟨n.down,hh.2,hh.1⟩)

theorem DecodedHeights.finite (d : DecodedHeights k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    (lateValues c).Finite := by
  obtain ⟨P,b,hb⟩ := d.cover p h
  apply ((Finset.finite_toSet P).image Subtype.val).subset
  intro ν hv
  obtain ⟨n,hn,hn'⟩ := d.hits hv b
  obtain ⟨v,hv',hv''⟩ := hb n hn'
  exact ⟨v,hv',hv''.unique hn h.strict⟩

end InfinitaryCombinatorics.PCF

/-!
# Exact monochromatic height scales, not just upper bounds
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

theorem DecodedHeights.scale (d : DecodedHeights k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hz : IsCofinal Z) (hZ : ∀ n ∈ Z, LandsAt k t a c ν n) :
    SpectralTrace (fun n : ULift.{u} ℕ => c (n.down+1)) (heightFr Z) ν ν := by
  refine heightTrace_of_unique (p.late_regular h) (p.late_width h) hz ?_
  rintro ξ ⟨D,hd,he,ht⟩
  have hf := freeHeights_of_extends hd he
  have hin : D.Eventually fun n => n.down ∈ Z := he _ ⟨0,fun _ _ hy hn => hn hy⟩
  by_contra hn
  exact hd.1.not_eventually_false (D.eventually_mono (D.eventually_and (d D hf ξ ht) hin)
    fun n hh => hn (hh.1.unique (hZ n.down hh.2) h.strict))

theorem DecodedHeights.mem_iff (d : DecodedHeights k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    ν ∈ lateValues c ↔ IsCofinal {n | LandsAt k t a c ν n} := by
  refine ⟨d.hits,fun hh => ?_⟩
  obtain ⟨D,hd,he⟩ := exists_ultrafilterDual_ideal_extending _ (heightFr_proper.{u} hh)
  obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed (p.late_regular h) hd
  have heq : ξ = ν := HeightHit.eq_of_trace ⟨D,hd,he,ht⟩ (d.scale p h hh (fun _ hm => hm))
  exact ⟨D,freeHeights_of_extends hd he,heq ▸ ht⟩

structure HeightPalette (k : Point δ → Cardinal.{u}) (t : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) : Prop where
  decoded : DecodedHeights k t a c
  finite : (lateValues c).Finite
  covers : ∃ b, ∀ n ≥ b, ∃ ν ∈ lateValues c, LandsAt k t a c ν n
  reads : ∀ ν, ν ∈ lateValues c ↔ IsCofinal {n | LandsAt k t a c ν n}
  exactTrace : ∀ ν Z, IsCofinal Z → (∀ n ∈ Z, LandsAt k t a c ν n) →
    SpectralTrace (fun n : ULift.{u} ℕ => c (n.down+1)) (heightFr Z) ν ν

theorem DecodedHeights.palette (d : DecodedHeights k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    HeightPalette k t a c := by
  obtain ⟨_,b,hb⟩ := d.cover p h
  refine ⟨d,d.finite p h,⟨b,fun n hn => ?_⟩,fun _ => d.mem_iff p h,
    fun _ _ => d.scale p h⟩
  obtain ⟨v,_,hv⟩ := hb n hn
  exact ⟨v.val,v.property,hv⟩

end InfinitaryCombinatorics.PCF

/-!
# A strict order gap separates any two recurrent height colours
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

theorem LandsAt.below (hv : LandsAt k t a c ν d) : c (d+1) < ν := by
  obtain ⟨s,_,hs,he⟩ := hv
  exact (hs.trans_lt (finStep_lt_omegaStep _ _)).trans ((Order.lt_succ _).trans_eq he)

theorem LandsAt.above (hv : LandsAt k t a c ν d)
    {m : ℕ} (hm : 0 < m) (hw : LandsAt k t a c τ m)
    (h : CutRowData k μ G C) (hlt : ν < τ) : ν < c (m+1) := by
  obtain ⟨s,_,_,he⟩ := hv
  obtain ⟨q,_,hq,hq'⟩ := hw
  have hlo : omegaStep (k s) ≤ k q := by
    by_contra! hx
    exact hlt.not_ge (hq'.symm.trans_le
      ((Order.succ_le_succ (omegaStep_le hx (omegaStep_singular (h.aleph s)))).trans_eq he))
  refine he.symm.trans_lt (((Order.succ_le_succ hlo).trans_lt ?_).trans_eq hq.symm)
  exact finStep_strictMono (k q) (show 1 < a+m+1 by omega)

theorem HeightPalette.separated (w : HeightPalette k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hν : ν ∈ lateValues c) (hτ : τ ∈ lateValues c) (hlt : ν < τ) :
    IsCofinal {n | c (n+1) < ν} ∧ IsCofinal {n | ν < c (n+1)} ∧
      ∃ b, ∀ n ≥ b, c (n+1) ≠ ν := by
  have hv := (w.reads ν).mp hν
  have hu := (w.reads τ).mp hτ
  refine ⟨fun b => ?_,fun b => ?_,?_⟩
  · obtain ⟨n,hn,hb⟩ := hv b
    exact ⟨n,LandsAt.below hn,hb⟩
  · obtain ⟨n,hn,_⟩ := hv b
    obtain ⟨m,hm,hb⟩ := hu (b+1)
    exact ⟨m,LandsAt.above hn (by omega : 0 < m) hm h hlt,by omega⟩
  obtain ⟨b,hb⟩ := w.covers
  obtain ⟨r,hr⟩ := p.avoid_label ν
  refine ⟨max b r,fun n hn => ?_⟩
  obtain ⟨_,_,s,_,hs,_⟩ := hb _ (le_of_max_le_left hn)
  exact hr _ (le_of_max_le_right hn) (hs.trans_lt (finStep_lt (h.below s) h.singular _))

end InfinitaryCombinatorics.PCF

/-!
# Opposite jumps between consecutive actual fixed-row readings on the same ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

def HeightCrossings (c : ℕ → Cardinal.{u}) (ν : Cardinal.{u}) : Prop :=
  IsCofinal {n | c (n+1) < ν ∧ ν < c (n+2)} ∧
    IsCofinal {n | ν < c (n+1) ∧ c (n+2) < ν}

theorem cofinal_step_boundary {P : ℕ → Prop}
    (hp : IsCofinal {n | P n}) (hn : IsCofinal {n | ¬ P n}) :
    IsCofinal {n | P n ∧ ¬ P (n+1)} := by
  intro b
  obtain ⟨n,hn',hb⟩ := hp b
  obtain ⟨m,hm,hmin⟩ := hn n
  by_contra hbad
  apply hm
  clear hm
  induction m,hmin using Nat.le_induction with
  | base => exact hn'
  | succ m hm' ih =>
    exact Classical.byContradiction fun hx => hbad ⟨m,⟨ih,hx⟩,hb.trans hm'⟩

theorem HeightPalette.crossings (w : HeightPalette k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hν : ν ∈ lateValues c) (hτ : τ ∈ lateValues c) (hlt : ν < τ) :
    HeightCrossings c ν := by
  obtain ⟨hv,hu,r,hr⟩ := w.separated p h hν hτ hlt
  have hu' : IsCofinal {n | ¬ c (n+1) < ν} := by
    intro b
    obtain ⟨n,hn,hb⟩ := hu b
    exact ⟨n,not_lt_of_gt hn,hb⟩
  have hv' : IsCofinal {n | ¬ ν < c (n+1)} := by
    intro b
    obtain ⟨n,hn,hb⟩ := hv b
    exact ⟨n,not_lt_of_gt hn,hb⟩
  constructor
  · intro b
    obtain ⟨n,⟨hn,hn'⟩,hb⟩ := cofinal_step_boundary hv hu' (max b r)
    exact ⟨n,⟨hn,(le_of_not_gt hn').lt_of_ne (hr (n+1) (by omega)).symm⟩,le_of_max_le_left hb⟩
  intro b
  obtain ⟨n,⟨hn,hn'⟩,hb⟩ := cofinal_step_boundary hu hv' (max b r)
  exact ⟨n,⟨hn,(le_of_not_gt hn').lt_of_ne (hr (n+1) (by omega))⟩,le_of_max_le_left hb⟩

theorem HeightPalette.least_or_cross (w : HeightPalette k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (z : RowThreshold k t c σ) :
    PersistentLanding k t a c σ univ ∨ HeightCrossings c σ := by
  by_cases hv : ∃ ν ∈ lateValues c, σ < ν
  · obtain ⟨ν,hν,hl⟩ := hv
    exact Or.inr (w.crossings p h z.least.1 hν hl)
  obtain ⟨b,hb⟩ := w.covers
  refine Or.inl ⟨b,fun n hn _ => ?_⟩
  obtain ⟨ν,hν,hh⟩ := hb n hn
  have he : σ = ν := le_antisymm (z.least.2 hν) (le_of_not_gt fun hl => hv ⟨ν,hν,hl⟩)
  exact he.symm ▸ hh

end InfinitaryCombinatorics.PCF

/-!
# Sh:805, Theorem 2.7: all height laws on the entire axis, with no thinning
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

def HeightDichotomy (k : Point δ → Cardinal.{u}) (t : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) : Prop :=
  HeightPalette k t a c ∧
    (PersistentLanding k t a c σ univ ∨ HeightCrossings c σ) ∧
    ∀ ν ∈ lateValues c, ∀ τ ∈ lateValues c, ν < τ → HeightCrossings c ν

theorem DecodedHeights.dichotomy (d : DecodedHeights k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (z : RowThreshold k t c σ) : HeightDichotomy k t a c σ := by
  have w := d.palette p h
  exact ⟨w,w.least_or_cross p h z,fun _ hv _ hw => w.crossings p h hv hw⟩

theorem FiniteRowClub.stationary_palette (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c σ, FirstGapLadder k μ S i t a e c ∧ RowThreshold k t c σ ∧
          (HeightDichotomy k t a c σ ∨ OuterReentry k t a c σ ∨
            (μ < c 0 ∧ IsCofinal {n | μ < c (n+1)})) ∧
          (c 0 ≤ omegaSquareStep (k t) → HeightDichotomy k t a c σ) ∧
          ∀ U : Ideal (Point δ), U.IsUltrafilterDual → ((Ideal.finiteSet ℕ).pushforward e).Le U →
            ThresholdResponse k i U σ (c 0)} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨a,ha⟩ := hf.stationary_threshold hm hd hu hk hb hg hc he hw hbad hS
  refine ⟨a,PcfProject.stationary_mono ?_ ha⟩
  rintro i ⟨hi,hi',hik,hcf,t,e,c,σ,_,p,_,_,_,z,_,_,_,hr⟩
  exact ⟨hi,hi',hik,hcf,t,e,c,σ,p,z,
    (z.decodes p h hd he).imp_left fun d => d.dichotomy p h z,
    fun hx => (z.decode_square p h hd he hx).dichotomy p h z,hr⟩

end InfinitaryCombinatorics.PCF
