import InfinitaryCombinatorics.PCF.OmegaLimitClub
import InfinitaryCombinatorics.PCF.PacketClub
import InfinitaryCombinatorics.PCF.PacketCriterion
import InfinitaryCombinatorics.PCF.StationaryIdeal
import InfinitaryCombinatorics.PCF.UpperCutTransfer
import InfinitaryCombinatorics.PCF.Sh805.RowLaws

/-!
# Stationary terminal jumps under failure of the row transfer

A fixed stationary trace supplies a uniform vertical threshold. The
original horizontal spectrum hypothesis is not a prescribed local scale.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section TracePlateau

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}

/-- A stationary trace on which the late finite addresses fall
into their own terminal generator, uniformly in the site. -/
structure TracePlateau (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ)) (d : ℕ) : Prop where
  stationary : PcfProject.Stationary E
  singular : ∀ i ∈ E, (k i).IsSingular
  rows : ∀ n : ℕ, ∀ τ < μ, OnSupport (fun j => finStep (k j) (n+1)) E τ →
    τ ∈ range (fun j => finStep (k j) (n+1))
  tail : ∀ j ∈ E, ∀ n ≥ d, (j,n+1) ∈ B (Order.succ (omegaStep (k j)))

theorem FiniteRowClub.trace_plateau (hf : FiniteRowClub k μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < k i)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hC : PcfProject.Stationary C) :
    ∃ E ⊆ C, ∃ d, TracePlateau k μ B E d := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose P hP hrow using hf
  have hlim := strictLimitPoints_isClub hcf (E := (univ : Set (Point δ)))
    (fun i => ⟨i,trivial,le_rfl⟩)
  have hall := stationary_inter_isClub hcf hC (hlim.inter hcf (IsClub.iInter hcf hω hP))
  have hb (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  have hr := rowArray_regular hb
  have hprog := rowArray_progressive hb hp
  choose m hm using fun i => omegaStep_tail (hb i) hr hprog (hw i)
    (r := fun n => (i,n+1)) (fun _ => rfl) (hB.generates _)
  obtain ⟨r,E,hE,hs,hconst⟩ := exists_stationary_eqOn_const_of_small_codomain
    hcf hω m hall
  have hsing (i) (hi : i ∈ E) : (k i).IsSingular :=
    hc.singular hg (isSuccLimit_of_mem_strictLimitPoints_univ (hE hi).2.1) hu (hk i)
  refine ⟨E,fun _ hj => (hE hj).1,r,hs,hsing,?_,?_⟩
  · exact fun n τ ht hon => hrow n τ ht (hon.mono (fun _ hj => mem_iInter.mp (hE hj).2.2 n))
  exact fun j hj n hn => hm j n ((show m j = r from hconst hj).trans_le hn)

theorem TracePlateau.restrict (h : TracePlateau k μ B E d)
    (hC : PcfProject.Stationary C) (he : C ⊆ E) : TracePlateau k μ B C d :=
  ⟨hC,fun j hj => h.singular j (he hj),fun n τ ht hon => h.rows n τ ht (hon.mono he),
    fun j hj => h.tail j (he hj)⟩

end TracePlateau

section TraceReflection

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}

/-- A stationary supply of intermediate cuts suffices. The target
cut may lie outside C; even the source j need not pass a packet test. -/
theorem stationary_packet_reflection
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hB : JechSystem (rowArray k) B)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : PcfProject.Stationary {t ∈ C | HighPackets k B C t}) :
    ∃ D : Set (Point δ), IsClub D ∧ ∀ i ∈ D, HighPackets k B C i →
      ∀ j ∈ C ∩ D, j < i → (j,0) ∈ B (Order.succ (omegaStep (k i))) := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  let X := {t ∈ C | HighPackets k B C t}
  have hx : ∀ t ∈ X, HighPackets k B C t := fun _ ht => ht.2
  unfold HighPackets at hx
  choose! w hw' using hx
  obtain ⟨N,Y,hT,hs,hN⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω w
    hC
  have row (n : ℕ) := stationary_rowPacket (k := k) (B := B) (C := C) hd hu hs (max N n)
    (fun i hi => hw' i (hT hi) _ ((show w i = N from hN hi).trans_le (le_max_left _ _)))
  choose E he he' hex using row
  choose ε r hp using hex
  choose α hα using fun n => exists_gt (ε n)
  let Z (n) := StrictLimitPoints (E n) ∩ Ici (α n)
  have hz (n) : IsClub (Z n) := (strictLimitPoints_isClub hcf
    (stationary_isCofinal (he' n))).inter hcf (PcfProject.isClub_Ici _)
  refine ⟨⋂ n, Z n,IsClub.iInter hcf hω hz,?_⟩
  intro i hi htarget j hj hji
  have ha (t) := (hu.trans (hk t)).le
  have hb (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hr := rowArray_regular ha
  obtain ⟨s,hrows⟩ := htarget.rows
    ha hb hB (hw i)
  apply ((hB.closed _).subset : pcfClosure (rowArray k) (B (Order.succ (omegaStep (k i)))) ⊆ _)
  apply omegaStep_support (ha j) hr (hw j) (r := fun n => (j,n+1)) (fun _ => rfl)
  intro n
  let t := max n s
  have hi' := (mem_iInter.mp hi t).1
  have hj' : ε t < j := (hα t).trans_le (mem_iInter.mp hj.2 t).2
  refine ⟨max N t,(le_max_left n s).trans (le_max_right _ _),?_⟩
  exact RowPacket.reflect hB (fun x hx => (hT (he t hx)).1) hi' hj.1 hj' hji (hp t)
    (fun m hm => hrows m (((le_max_right n s).trans (le_max_right _ _)).trans hm))

end TraceReflection

section TraceTransfer

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}

theorem TracePlateau.transfer (h : TracePlateau k μ B C d)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hT : IsClub T)
    (hcut : ∀ i ∈ T, HighPackets k B C i) :
    OmegaOneClub k μ := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  obtain ⟨D,hD,hcl⟩ := stationary_packet_reflection (C := C) hd hu hk hB hw
    (stationary_mono (S := C ∩ T) (fun i hi => ⟨hi.1,hcut i hi.2⟩)
      (stationary_inter_isClub hcf h.stationary hT))
  let E := C ∩ (D ∩ T)
  have hE : E ⊆ D ∩ T := inter_subset_right
  have hs : PcfProject.Stationary E :=
    stationary_inter_isClub hcf h.stationary (hD.inter hcf hT)
  have h' := h.restrict hs inter_subset_left
  have hsing := h'.singular
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hlim (i) (hi : i ∈ StrictLimitPoints E) :=
    isSuccLimit_of_mem_strictLimitPoints_univ (strictLimitPoints_mono (subset_univ E) hi)
  have hl (i) (hi : i ∈ StrictLimitPoints E) := hc.singular hg (hlim i hi) hu (hk i)
  have ha (i) (_ : i ∈ StrictLimitPoints E) : Order.succ (omegaStep (k i)) < μ := by
    obtain ⟨t,hit⟩ := exists_gt i
    obtain ⟨j,hj,htj⟩ := stationary_isCofinal hs t
    have hij := hit.trans_le htj
    exact hm.isSuccLimit.succ_lt ((omegaStep_le (hg hij) (hsing j hj)).trans_lt (hb _))
  have hlt (i) (hi : i ∈ StrictLimitPoints E) (j) (_ : j ∈ E) (hj : j < i) :
      Order.succ (omegaStep (k j)) < k i := by
    obtain ⟨z,hz,hjz,hzi⟩ := hi.2 j hj
    exact (hl i hi).isSuccLimit.succ_lt
      ((omegaStep_le (hg hjz) (hsing z hz)).trans_lt (hg hzi))
  have hupp (i) (hi : i ∈ StrictLimitPoints E) (ν)
      (hon : OnSupport (fun j => Order.succ (omegaStep (k j))) (E ∩ Iio i) ν) :
      ν ≤ Order.succ (omegaStep (k i)) := by
    have hti := strictLimitPoints_subset_of_dirSupClosed (hD.inter hcf hT).dirSupClosed
      (strictLimitPoints_mono hE hi)
    let p (j : Point δ) := (j,0)
    have hr := rowArray_regular (k := k) (fun j => (hu.trans (hk j)).le)
    have hp (j) : #(Point δ) < rowArray k (p j) :=
      (mk_ord_toType δ).trans_lt ((hk j).trans ((lt_omegaStep _).trans (Order.lt_succ _)))
    apply Order.lt_succ_iff.mp
    apply (below_iff_onSupport (a := rowArray k ∘ p) (fun j => hr (p j))).mp
      ((hB.generates _).comap p hr hp).small
    exact hon.mono (fun j hj => hcl i hti.1 (hcut i hti.2) j ⟨hj.1.1,hj.1.2.1⟩ hj.2)
  have hlow := omega_row_lower h0 hp hg hc hB h'.tail h'.rows hsing hl
  have htr := hlow.transfer_of_upper
    (fun i => isRegular_succ (((hu.trans (hk i)).trans (lt_omegaStep _)).le))
    (fun i => (mk_ord_toType δ).trans_lt ((hk i).trans
      ((lt_omegaStep _).trans (Order.lt_succ _)))) (fun ν => (hB.generates ν).comap
      (fun j => (j,0)) (rowArray_regular h0)
      (fun j => (hp j).trans ((lt_omegaStep _).trans (Order.lt_succ _))))
    (fun _ => ((lt_omegaStep _).trans (Order.lt_succ _)).le)
    hg.monotone hc he hl ha hlt hupp
  exact ⟨_,strictLimitPoints_isClub hcf (stationary_isCofinal hs),
    fun τ ht htcf => htr τ ht (htcf.mono subset_union_right)⟩

end TraceTransfer

section TraceEscapes

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}

/-- At every site of this stationary set of cuts the finite-row
escapes occur at arbitrarily large heights on the same trace E. -/
theorem TracePlateau.stationary_escapes (h : TracePlateau k μ B E d)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hn : ¬ OmegaOneClub k μ) :
    PcfProject.Stationary {i ∈ StrictLimitPoints E | ∀ n : ℕ, ∃ m ≥ n, RowEscape k E i m} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  intro T hT
  by_contra hx
  apply hn
  have hc' := strictLimitPoints_isClub hcf (stationary_isCofinal h.stationary)
  refine h.transfer hm hd hu hk hb hg hc he hw hB (hc'.inter hcf hT) ?_
  intro i hi
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ E) hi.1)
  have hs := hc.singular hg hl hu (hk i)
  have hμ : omegaStep (k i) < μ := by
    obtain ⟨t,hit⟩ := exists_gt i
    obtain ⟨j,hj,htj⟩ := stationary_isCofinal h.stationary t
    exact (omegaStep_le (hg (hit.trans_le htj)) (h.singular j hj)).trans_lt (hb j)
  by_contra hh
  apply hx
  refine ⟨i,⟨hi.1,fun n => ?_⟩,hi.2⟩
  by_contra he'
  apply hh
  refine ⟨n,fun m hm' => ?_⟩
  exact (rowPacket_iff_no_escape (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) hg hc hB hl hs hm hμ (h.rows m)).mpr
      (fun hesc => he' ⟨m,hm',hesc⟩)

/-- Common site trace and cut, variable ultrafilter and variable
height. The ordinal label bound escapes to the second block. -/
def EscapingLaws (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (i : Point δ) (d : ℕ) (A : ℕ → Ideal (Point δ)) : Prop :=
  ∀ n, CutLaw E i (A n) ∧ ∃ m ≥ max d n, ∃ ν, finStep (omegaStep (k i)) (m+1) ≤ ν ∧
    HasTrueCofinality (frame (pairedRow k (fun _ => m)) (A n)) (length ν)

theorem escapingLaws_of_escapes (h : ∀ n : ℕ, ∃ m ≥ n, RowEscape k E i m)
    (d : ℕ) : ∃ A, EscapingLaws k E i d A := by
  choose m hm hesc using fun n => h (max d n)
  have aux (n) : ∃ U : Ideal (Point δ), CutLaw E i U ∧ ∃ ν,
      finStep (omegaStep (k i)) (m n+1) ≤ ν ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => m n)) U) (length ν) := by
    obtain ⟨ν,⟨_,U,hu,hs,hf,ht⟩,hl⟩ := hesc n
    exact ⟨U,⟨hu,hs,hf⟩,ν,hl,ht⟩
  choose A ha ht using aux
  exact ⟨A,fun n => ⟨ha n,m n,hm n,ht n⟩⟩

end TraceEscapes

section TraceLimit

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
variable {A : ℕ → Ideal (Point δ)}

theorem EscapingLaws.proper (h : EscapingLaws k E i d A) :
    ((Ideal.finiteSet ℕ).fubini A).IsProper :=
  fun hs => Ideal.finiteSet_isProper.not_eventually_of_forall_not
    (P := fun n => (A n).Small (fun _ => True)) (fun n => (h n).1.ultra.1) hs

theorem EscapingLaws.limit_law (h : EscapingLaws k E i d A)
    (hu : U.IsUltrafilterDual) (hl : ((Ideal.finiteSet ℕ).fubini A).Le U) :
    CutLaw E i U := by
  refine ⟨hu,hl _ ?_,fun j hj => hl _ ?_⟩
  · exact (Ideal.finiteSet ℕ).eventually_of_forall (fun n => (h n).1.sites)
  exact (Ideal.finiteSet ℕ).eventually_of_forall (fun n => (h n).1.finalSeg j hj)

/-- Every lower-generator test fails eventually along the
sequence of *actual* finite-row laws. -/
theorem TracePlateau.avoid (h : TracePlateau k μ B E d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (ha : EscapingLaws k E i d A)
    (hl : τ < omegaStep (omegaStep (k i))) :
    ((Ideal.finiteSet ℕ).fubini A).Small (fun j => (j,0) ∈ B τ) := by
  obtain ⟨r,hr⟩ := below_omegaStep hl
  apply (Ideal.finiteSet ℕ).eventually_mono (P := fun n => r ≤ n)
  · exact (Ideal.finiteSet_small_iff _).mpr
      ((finite_Iio r).subset (fun _ hn => lt_of_not_ge hn))
  intro n hn
  obtain ⟨hu,m,hm,ν,hν,ht⟩ := ha n
  apply (hu.ultra.small_iff_not_eventually _).mpr
  intro he
  have hle := pairedRow_le_of_generator hk hp hB hu.ultra ht (ρ := τ)
    ((A n).eventually_mono ((A n).eventually_and hu.sites he) fun j hj =>
      hB.transitive _ (j,0) hj.2 (h.tail j hj.1.1 m ((le_max_left _ _).trans hm)))
  have hnm := hn.trans ((le_max_right _ _).trans hm)
  exact hr.not_ge ((((finStep_strictMono _).monotone (Nat.succ_le_succ hnm)).trans hν).trans hle)

theorem TracePlateau.terminal_limit (h : TracePlateau k μ B E d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (ha : EscapingLaws k E i d A)
    (hu : U.IsUltrafilterDual) (hl : ((Ideal.finiteSet ℕ).fubini A).Le U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    omegaStep (omegaStep (k i)) < τ := by
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  have hp' (j) := (hp j).trans (base_lt_horizontalRow k 0 j)
  have hg := (hB.generates τ).comap (fun j => (j,0)) (rowArray_regular hk) hp'
  have hle : omegaStep (omegaStep (k i)) ≤ τ :=
    le_of_not_gt (fun hv => ultra_generator hr hp' hg hu ht (hl _ (h.avoid hk hp hB ha hv)))
  obtain ⟨ν,hν,hν'⟩ := ultra_tcf_indexed hr hu
  have hτ : τ.IsRegular := unique_tcf _ hν' ht ▸ hν
  exact lt_of_le_of_ne hle (fun he =>
    (omegaStep_singular ((hk i).trans (lt_omegaStep _).le)).not_isRegular (he.symm ▸ hτ))

end TraceLimit

section StationaryTailClub

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}

/-- A sequence of actual finite-row jumps, together with control
of every site-law extension of its cofinite lower limit. -/
def TailJumpSystem (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (i : Point δ) (d : ℕ) : Prop :=
  ∃ A, EscapingLaws k E i d A ∧ ∀ U : Ideal (Point δ), U.IsUltrafilterDual →
    ((Ideal.finiteSet ℕ).fubini A).Le U → CutLaw E i U ∧
      ∃ τ, omegaStep (omegaStep (k i)) < τ ∧
        HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)

/-- Select the trace and the height threshold once. *Every*
stationary subtrace has a stationary set of receiving cuts. -/
theorem FiniteRowClub.stationary_jump_systems (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : PcfProject.Stationary C) (hn : ¬ OmegaOneClub k μ) :
    ∃ E ⊆ C, PcfProject.Stationary E ∧ ∃ d : ℕ,
      ∀ T ⊆ E, PcfProject.Stationary T →
        PcfProject.Stationary {i ∈ StrictLimitPoints T | TailJumpSystem k T i d} := by
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨A,hA⟩ := jech_9_5 (rowArray_regular h0) (rowArray_progressive h0 hp)
  obtain ⟨E,hE,d,h⟩ := hf.trace_plateau hd hu hk hg hc hw hA hC
  refine ⟨E,hE,h.stationary,d,fun T ht hs => ?_⟩
  have h' := h.restrict hs ht
  refine stationary_mono ?_ (h'.stationary_escapes hm hd hu hk hb hg hc he hw hA hn)
  intro i hi
  obtain ⟨L,hL⟩ := escapingLaws_of_escapes hi.2 d
  refine ⟨hi.1,L,hL,fun U hu' hl => ⟨hL.limit_law hu' hl,?_⟩⟩
  obtain ⟨τ,_,htcf⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular h0 (j,0)) hu'
  exact ⟨τ,h'.terminal_limit h0 hp hA hL hu' hl htcf,htcf⟩

/-- The actual terminal row on any given stationary set C has
stationarily many cuts with a tail value above the second ω-limit. -/
theorem FiniteRowClub.stationary_terminal_jumps (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : PcfProject.Stationary C) (hn : ¬ OmegaOneClub k μ) :
    PcfProject.Stationary {i ∈ StrictLimitPoints C | ∃ U, CutLaw C i U ∧
      ∃ τ, omegaStep (omegaStep (k i)) < τ ∧
        HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)} := by
  obtain ⟨E,hE,hs,_,h⟩ := hf.stationary_jump_systems hm hd hu hk hb hg hc he hw hC hn
  refine stationary_mono ?_ (h E Subset.rfl hs)
  intro i hi
  obtain ⟨A,ha,hA⟩ := hi.2
  obtain ⟨U,hU,hl⟩ := exists_ultrafilterDual_ideal_extending _ ha.proper
  obtain ⟨hcut,hv⟩ := hA U hU hl
  exact ⟨strictLimitPoints_mono hE hi.1,U,
    ⟨hU,U.eventually_mono hcut.sites (fun _ hj => ⟨hE hj.1,hj.2⟩),hcut.finalSeg⟩,hv⟩

/-- A test on only the selected terminal factors suffices. Every
tail law is tested on C at the specified cut, but there is no test
on bounded subtraces and no pp bound at kᵢ in this criterion. -/
theorem FiniteRowClub.omega_of_stationary_tail_bound (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : PcfProject.Stationary C) (hT : IsClub T)
    (hbnd : ∀ i ∈ T, i ∈ StrictLimitPoints C → ∀ U, CutLaw C i U → ∀ τ,
      HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) →
        τ ≤ omegaStep (omegaStep (k i))) : OmegaOneClub k μ := by
  by_contra hn
  obtain ⟨i,⟨hi,U,hU,τ,ht,hv⟩,hit⟩ :=
    hf.stationary_terminal_jumps hm hd hu hk hb hg hc he hw hC hn T hT
  exact ht.not_ge (hbnd i hit hi U hU τ hv)

end StationaryTailClub

end InfinitaryCombinatorics.PCF
