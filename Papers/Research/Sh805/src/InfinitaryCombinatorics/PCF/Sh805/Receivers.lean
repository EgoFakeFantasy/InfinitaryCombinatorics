import InfinitaryCombinatorics.PCF.Sh805.CountableRows

/-!
# A common system of generators and the receiver trace

A receiver tests the actual terminal row on a club of initial cuts.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section CrossRowPacket

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

theorem RowPacket.cross {Z : Set (Point δ)} {j ε : Point δ} {n s : ℕ}
    (hB : JechSystem (rowArray k) B)
    (he : Z ⊆ T) (hi : i ∈ StrictLimitPoints Z)
    (hj : j ∈ C) (hle : ε < j) (hji : j < i)
    (hb : ∀ t ∈ Z, RowPacket k B C t n ε s)
    (h : ∀ m ≥ n, ∃ α < i, ∀ t ∈ T, α < t → t < i →
      (t,m+1) ∈ B (Order.succ (omegaStep (k i)))) :
    (j,n+1) ∈ B (Order.succ (omegaStep (k i))) := by
  classical
  let W := (Icc n s : Set ℕ)
  haveI : Finite W := (finite_Icc n s).to_subtype
  letI : Nonempty (Iio i) := ⟨⟨j,hji⟩⟩
  choose b hb' hu using fun m : W => h m.val m.property.1
  let f (m : W) : Iio i := ⟨b m,hb' m⟩
  obtain ⟨β,hβ⟩ := (finite_range f).bddAbove
  obtain ⟨t,ht,hlt,hti⟩ := hi.2 (max β.val j) (max_lt β.property hji)
  obtain ⟨hβt,hjt⟩ := max_lt_iff.mp hlt
  obtain ⟨m,hm,hm',hm''⟩ := hb t ht j hj hle hjt
  let x : W := ⟨m,hm,hm'⟩
  have hbt : b x ≤ β.val := hβ (mem_range_self x)
  exact hB.transitive _ (t,m+1) (hu x t (he ht) (hbt.trans_lt hβt) hti) hm''

theorem cross_packet_reflection
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hB : JechSystem (rowArray k) B)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : PcfProject.Stationary {t ∈ T | HighPackets k B C t}) :
    ∃ D : Set (Point δ), IsClub D ∧ ∀ i ∈ D, HighPackets k B T i →
      ∀ j ∈ C ∩ D, j < i → (j,0) ∈ B (Order.succ (omegaStep (k i))) := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  let X := {t ∈ T | HighPackets k B C t}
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
  exact RowPacket.cross hB (fun x hx => (hT (he t hx)).1) hi' hj.1 hj' hji (hp t)
    (fun m hm => hrows m (((le_max_right n s).trans (le_max_right _ _)).trans hm))

end CrossRowPacket

section TerraceTrace

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

structure TraceTerrace (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (C : Set (Point δ))
    (P : ℕ → Set (Point δ)) (r : ℕ → ℕ) : Prop where
  level : ∀ d, TracePlateau k μ B (P d) (r d)
  below : ∀ d, P d ⊆ C
  mono : Monotone P
  cover : ∀ j ∈ C, ∃ d, j ∈ P d

theorem traceTerrace_of_club
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hB : JechSystem (rowArray k) B)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : IsClub C) (hs : ∀ j ∈ C, (k j).IsSingular)
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1))) :
    ∃ P r, TraceTerrace k μ B C P r := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  choose m hm using fun j => omegaStep_tail (h0 j) (rowArray_regular h0)
    (rowArray_progressive h0 hp) (hw j)
    (r := fun n => (j,n+1)) (fun _ => rfl) (hB.generates _)
  obtain ⟨b,E,hE,hst,he⟩ := exists_stationary_eqOn_const_of_small_codomain
    hcf hω m (isClub_stationary hcf hC)
  let P (d : ℕ) := {j ∈ C | m j ≤ max b d}
  refine ⟨P,fun d => max b d,?_,fun _ _ hj => hj.1,?_,?_⟩
  · intro d
    refine ⟨?_,fun j hj => hs j hj.1,fun n ρ hρ hon =>
      hr n ρ hρ (hon.mono (fun _ hj => hj.1)),fun j hj n hn => hm j n (hj.2.trans hn)⟩
    exact stationary_mono (fun j hj => ⟨hE hj,(show m j = b from he hj).trans_le
      (le_max_left _ _)⟩) hst
  · exact fun _ _ hn _ hj => ⟨hj.1,hj.2.trans (max_le_max le_rfl hn)⟩
  exact fun j hj => ⟨m j,hj,le_max_right _ _⟩

end TerraceTrace

section RisingTest

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

theorem TracePlateau.jump_of_no_packets (h : TracePlateau k μ B E d)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hB : JechSystem (rowArray k) B) (hi : Order.IsSuccLimit i)
    (hnt : ¬ HighPackets k B E i) : TailJumpSystem k E i d := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hs := hc.singular hg hi hu (hk i)
  obtain ⟨t,hit⟩ := exists_gt i
  obtain ⟨j,hj,htj⟩ := stationary_isCofinal h.stationary t
  have hμ := (omegaStep_le (hg (hit.trans_le htj)) (h.singular j hj)).trans_lt (hb j)
  have hesc (n : ℕ) : ∃ m ≥ n, RowEscape k E i m := by
    by_contra he'
    apply hnt
    exact ⟨n,fun m hm' =>
      (rowPacket_iff_no_escape h0 hp hg hc hB hi hs hm hμ (h.rows m)).mpr
        (fun hx => he' ⟨m,hm',hx⟩)⟩
  obtain ⟨A,ha⟩ := escapingLaws_of_escapes hesc d
  refine ⟨A,ha,fun U hU hl => ⟨ha.limit_law hU hl,?_⟩⟩
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun q => rowArray_regular h0 (q,0)) hU
  exact ⟨τ,h.terminal_limit h0 hp hB ha hU hl ht,ht⟩

theorem TraceTerrace.reflector (h : TraceTerrace k μ B C P r)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (d : ℕ) :
    ∃ e ≥ d, ∃ D : Set (Point δ), IsClub D ∧ ∀ i ∈ C ∩ D, Order.IsSuccLimit i →
      (∀ j ∈ P d ∩ D, j < i → (j,0) ∈ B (Order.succ (omegaStep (k i)))) ∨
        TailJumpSystem k (P e) i (r e) := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  let T := {t ∈ C | HighPackets k B (P d) t}
  by_cases hT : PcfProject.Stationary T
  · have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
      simpa only [mk_nat,lift_aleph0,hco] using
        (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
    choose! m hm' using h.cover
    obtain ⟨b,F,hF,hs,hb'⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω m hT
    let e := max d b
    have ht : PcfProject.Stationary {t ∈ P e | HighPackets k B (P d) t} := by
      refine stationary_mono ?_ hs
      exact fun t hft => ⟨h.mono ((show m t = b from hb' hft).trans_le
        (le_max_right d b)) (hm' t (hF hft).1),(hF hft).2⟩
    obtain ⟨D,hD,hcl⟩ := cross_packet_reflection hd hu hk hB hw ht
    refine ⟨e,le_max_left _ _,D,hD,?_⟩
    intro i hi hl
    by_cases hv : HighPackets k B (P e) i
    · exact Or.inl (hcl i hi.2 hv)
    exact Or.inr ((h.level e).jump_of_no_packets hm hd hu hk hb hg hc hB hl hv)
  simp only [PcfProject.Stationary,not_forall] at hT
  obtain ⟨D,hD,hx⟩ := hT
  refine ⟨d,le_rfl,D,hD,fun i hi hl => Or.inr ?_⟩
  exact (h.level d).jump_of_no_packets hm hd hu hk hb hg hc hB hl
    (fun hpass => hx ⟨i,⟨hi.1,hpass⟩,hi.2⟩)

end RisingTest

section PlateauComparison

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

/-- No choice of tail ultrafilter gives the cut's nominal value
or anything smaller. This statement is about the specific E. -/
def AboveTrace (k : Point δ → Cardinal.{u}) (E : Set (Point δ)) (i : Point δ) : Prop :=
  ∀ U, CutLaw E i U → ∀ τ,
    HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) →
      horizontalRow k 0 i < τ

end PlateauComparison

section ReceiverClub

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

theorem AboveTrace.not_captured (h : AboveTrace k E i)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hx : i ∈ StrictLimitPoints (E ∩ D))
    (hm : ∀ j ∈ E ∩ D, j < i → (j,0) ∈ B (Order.succ (omegaStep (k i)))) : False := by
  let X := (E ∩ D) ∩ Iio i
  have hx' : i ∈ StrictLimitPoints X := by
    refine ⟨hx.1,fun t ht => ?_⟩
    obtain ⟨j,hj,hjt,hji⟩ := hx.2 t ht
    exact ⟨j,⟨hj,hji⟩,hjt,hji⟩
  obtain ⟨V,hv,hl⟩ := exists_ultrafilterDual_ideal_extending _ (strict_cut_proper hx')
  obtain ⟨hcut,he⟩ := cutWindow.law (X := X) (C := E) hv hl (fun _ hj => ⟨hj.1.1,hj.2⟩)
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hv
  exact (h V hcut ν ht).not_ge (terminal_le_of_mem hk hp hB hv ht
    (V.eventually_mono he fun j hj => hm j hj.1 hj.2))

/-- The target level map is fixed before any of the receiving
cuts, the tail ultrafilters or their values are chosen. -/
def ReceiverTests (k : Point δ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (P : ℕ → Set (Point δ)) (r f : ℕ → ℕ)
    (D : Set (Point δ)) : Prop :=
  ∀ i ∈ D, ∀ d, ((∀ j ∈ P d ∩ D, j < i → (j,0) ∈ B (Order.succ (omegaStep (k i)))) ∧
    ¬ AboveTrace k (P d) i) ∨ TailJumpSystem k (P (f d)) i (r (f d))

theorem TraceTerrace.receiver_tests (h : TraceTerrace k μ B C P r)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hC : IsClub C) :
    ∃ D ⊆ C, IsClub D ∧ (∀ i ∈ D, Order.IsSuccLimit i) ∧
      ∃ f : ℕ → ℕ, (∀ d, d ≤ f d) ∧ ReceiverTests k B P r f D := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose f hf Z hZ htest using h.reflector hm hd hu hk hb hg hc hw hB
  let W := C ∩ ⋂ d, Z d
  have hW : IsClub W := hC.inter hcf (IsClub.iInter hcf hω hZ)
  have hx (d) := strictLimitPoints_isClub hcf
    (stationary_isCofinal (stationary_inter_isClub hcf (h.level d).stationary hW))
  let Y := W ∩ ⋂ d, StrictLimitPoints (P d ∩ W)
  have hlim (i) (hi : i ∈ Y) := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) (mem_iInter.mp hi.2 0))
  refine ⟨Y,fun _ hi => hi.1.1,hW.inter hcf (IsClub.iInter hcf hω hx),hlim,f,hf,?_⟩
  intro i hi d
  have hwz : W ⊆ Z d := fun _ hj => mem_iInter.mp hj.2 d
  rcases htest d i ⟨hi.1.1,hwz hi.1⟩ (hlim i hi) with hcov | hjump
  · refine Or.inl ⟨fun j hj => hcov j ⟨hj.1,hwz hj.2.1⟩,?_⟩
    exact fun hv => hv.not_captured (fun j => (hu.trans (hk j)).le)
      (fun j => (mk_ord_toType δ).trans_lt (hk j)) hB (mem_iInter.mp hi.2 d)
      (fun j hj => hcov j ⟨hj.1,hwz hj.2⟩)
  exact Or.inr hjump

end ReceiverClub

section ReceiverData

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}
variable {f : ℕ → ℕ}

structure ReceiverData (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (C D : Set (Point δ)) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (P : ℕ → Set (Point δ)) (r f : ℕ → ℕ) : Prop where
  ambient : IsClub C
  rows : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
    ρ ∈ range (fun j => finStep (k j) (n+1))
  club : IsClub D
  sub : D ⊆ C
  limits : ∀ i ∈ D, Order.IsSuccLimit i
  system : JechSystem (rowArray k) B
  levels : TraceTerrace k μ B C P r
  enlarged : ∀ d, d ≤ f d
  tests : ReceiverTests k B P r f D

theorem FiniteRowClub.receiver_data (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {A : Set (Point δ)} (hA : IsClub A) :
    ∃ C ⊆ A, ∃ D B P r f, ReceiverData k μ C D B P r f := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose Q hQ hrow using hf
  have hlim := strictLimitPoints_isClub hcf (E := (univ : Set (Point δ)))
    (fun i => ⟨i,trivial,le_rfl⟩)
  let C := A ∩ (StrictLimitPoints univ ∩ ⋂ n, Q n)
  have hC : IsClub C := hA.inter hcf (hlim.inter hcf (IsClub.iInter hcf hω hQ))
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨B,hB⟩ := jech_9_5 (rowArray_regular h0) (rowArray_progressive h0 hp)
  have hs (j) (hj : j ∈ C) :=
    hc.singular hg (isSuccLimit_of_mem_strictLimitPoints_univ hj.2.1) hu (hk j)
  have hr (n : ℕ) (ρ) (ht : ρ < μ)
      (hon : OnSupport (fun j => finStep (k j) (n+1)) C ρ) :=
    hrow n ρ ht (hon.mono (fun _ hj => mem_iInter.mp hj.2.2 n))
  obtain ⟨P,r,h⟩ := traceTerrace_of_club hd hu hk hB hw hC hs hr
  obtain ⟨D,hD,hd',hl,f,hle,ht⟩ := h.receiver_tests hm hd hu hk hb hg hc hw hB hC
  exact ⟨C,inter_subset_left,D,B,P,r,f,hC,hr,hd',hD,hl,hB,h,hle,ht⟩

end ReceiverData

section LocalRowInputs

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}

theorem ReceiverData.cutRowData {A : Set (Point δ)} {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ}
    (R : ReceiverData k μ C A G P r f) (hm : μ.IsSingular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j))) :
    CutRowData k μ G C := ⟨hm,hu,hk,hb,hg,hc,hw,R.rows,R.system⟩

end LocalRowInputs

end InfinitaryCombinatorics.PCF
