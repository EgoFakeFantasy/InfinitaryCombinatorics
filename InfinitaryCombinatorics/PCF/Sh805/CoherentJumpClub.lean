import InfinitaryCombinatorics.PCF.Sh805.OmissionClub

/-!
# Selecting persistent packet windows or complete late escape
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

def FrequentRows (k : Point δ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ)) (i : Point δ) : Prop :=
  ∀ n : ℕ, ∃ m ≥ n, ∃ ε < i, ∃ r, RowPacket k B E i m ε r

theorem frequent_rows_step (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : PcfProject.Stationary T) (hp : ∀ i ∈ T, FrequentRows k B E i) (n : ℕ) :
    ∃ Y ⊆ T, PcfProject.Stationary Y ∧
      ∃ m ≥ n, ∃ ε r, ∀ i ∈ Y, RowPacket k B E i m ε r := by
  classical
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose! g hg hw using (fun i hi => hp i hi n)
  obtain ⟨m,Q,hQ,hqs,he⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hs
  obtain ⟨i,hi⟩ := stationary_nonempty hqs
  have hm := (hg i (hQ hi)).trans_eq (he hi)
  obtain ⟨Y,hY,hy,hl⟩ := stationary_rowPacket (k := k) (B := B) (C := E) hd hu hqs m
    (fun i hi => (show g i = m from he hi) ▸ hw i (hQ hi))
  exact ⟨Y,hY.trans hQ,hy,m,hm,hl⟩

def FullRowExit (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (i : Point δ) (n : ℕ) : Prop :=
  ∀ m ≥ n, RowEscape k E i m

theorem TracePlateau.frequent_or_all (h : TracePlateau k μ B E d)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hB : JechSystem (rowArray k) B)
    (hr : ∀ n : ℕ, ∀ τ < μ, OnSupport (fun j => finStep (k j) (n+1)) C τ →
      τ ∈ range (fun j => finStep (k j) (n+1))) :
    PcfProject.Stationary {i ∈ E | FrequentRows k B C i} ∨
      ∃ n, PcfProject.Stationary {i ∈ E | FullRowExit k C i n} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨D,hD,hx⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
  let F := E ∩ (D ∩ StrictLimitPoints E)
  have hF : PcfProject.Stationary F := stationary_inter_isClub hcf h.stationary
    (hD.inter hcf (strictLimitPoints_isClub hcf (stationary_isCofinal h.stationary)))
  have aux (i) (hi : i ∈ F) : ∃ n, FullRowExit k C i n := by
    by_contra he
    apply hx i hi.2.1
    refine ⟨hi.1,fun n => ?_⟩
    have hl := isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ _) hi.2.2)
    obtain ⟨t,hit⟩ := exists_gt i
    obtain ⟨j,hj,htj⟩ := stationary_isCofinal h.stationary t
    have hμ := (omegaStep_le (hg (hit.trans_le htj)) (h.singular j hj)).trans_lt (hb j)
    by_contra hno
    refine he ⟨n,fun m hmn => Classical.byContradiction fun hbad => ?_⟩
    exact hno ⟨m,hmn,(rowPacket_iff_no_escape (fun u => (hu.trans (hk u)).le)
      (fun u => (mk_ord_toType δ).trans_lt (hk u)) hg hc hB hl (h.singular i hi.1)
      hm hμ (hr m)).mpr hbad⟩
  choose! g hg' using aux
  obtain ⟨a,Q,hQ,hqs,he⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hF
  exact ⟨a,stationary_mono (fun i hi =>
    ⟨(hQ hi).1,(show g i = a from he hi) ▸ hg' i (hQ hi)⟩) hqs⟩

end InfinitaryCombinatorics.PCF

/-!
# A nested chain of stationary packet tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

structure StationaryPackets (k : Point δ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (S : ℕ → Set (Point δ)) (p q : ℕ → ℕ) (ε : Point δ) : Prop where
  sub : ∀ n, S n ⊆ E
  stationary : ∀ n, PcfProject.Stationary (S n)
  nested : Antitone S
  rise : ∀ n, n ≤ p n
  packet : ∀ n, ∀ i ∈ S n, RowPacket k B E i (p n) ε (q n)

theorem stationary_packet_chain (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (he : E ⊆ C) (h : PcfProject.Stationary {i ∈ E | FrequentRows k B C i}) :
    ∃ S p q ε, (∀ n, S n ⊆ E) ∧ StationaryPackets k B C S p q ε := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  let Z := {i ∈ E | FrequentRows k B C i}
  let X := {T : Set (Point δ) // T ⊆ Z ∧ PcfProject.Stationary T}
  have step (n) (A : X) : ∃ Y : X, Y.val ⊆ A.val ∧
      ∃ m ≥ n, ∃ ε r, ∀ i ∈ Y.val, RowPacket k B C i m ε r := by
    obtain ⟨T,hT,ht,hp⟩ := frequent_rows_step (E := C) hd hu A.property.2
      (fun i hi => (A.property.1 hi).2) n
    exact ⟨⟨T,hT.trans A.property.1,ht⟩,hT,hp⟩
  choose g hg hp using step
  let F : ℕ → X := Nat.rec ⟨Z,Subset.rfl,h⟩ g
  let Y (n) := (F (n+1)).val
  have hmono : Antitone Y := antitone_nat_of_succ_le (fun n => hg (n+1) (F (n+1)))
  have hs (n) : Y n ⊆ E := fun _ hi => ((F (n+1)).property.1 hi).1
  choose p' hpn b q' hb using fun n => hp n (F n)
  let z (n : ULift.{u} ℕ) := b n.down
  have hω : #(ULift.{u} ℕ) < Order.cof (Point δ) := by
    simpa only [mk_uLift,mk_nat,lift_aleph0,hco] using hu
  obtain ⟨ε',hε⟩ := not_isCofinal_iff.mp (show ¬ IsCofinal (range z) from
    fun hh => hω.not_ge ((Order.cof_le hh).trans mk_range_le))
  refine ⟨Y,p',q',ε',hs,fun n => (hs n).trans he,
    fun n => (F (n+1)).property.2,hmono,hpn,?_⟩
  intro n i hi j hj hle hji
  have hlt : b n < ε' := hε _ (mem_range_self (f := z) (ULift.up n))
  exact hb n i hi j hj (hlt.trans hle) hji

end InfinitaryCombinatorics.PCF

/-!
# The ideal generated by a nested family of cuts

The trace at each finite stage can be intersected with an
arbitrary given club A. Small means bounded below the cut
on some finite stage of the descending family.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

def packetTail (S : ℕ → Set (Point δ)) (A : Set (Point δ))
    (i : Point δ) (hi : ∃ t, t < i) (hs : Antitone S) : Ideal (Point δ) where
  Small P := ∃ n, ∃ t < i, ∀ j ∈ S n ∩ A, t < j → j < i → ¬ P j
  empty_small := ⟨0,hi.choose,hi.choose_spec,fun _ _ _ _ h => h⟩
  subset_small := by
    rintro _ _ ⟨n,t,ht,h⟩ hh
    exact ⟨n,t,ht,fun j hj hjt hji hp => h j hj hjt hji (hh _ hp)⟩
  union_small := by
    rintro _ _ ⟨n,t,ht,h⟩ ⟨m,s,hs',g⟩
    refine ⟨max n m,max t s,max_lt ht hs',?_⟩
    rintro j hj hm hji (ha|hb)
    · exact h j ⟨hs (le_max_left _ _) hj.1,hj.2⟩ ((le_max_left _ _).trans_lt hm) hji ha
    exact g j ⟨hs (le_max_right _ _) hj.1,hj.2⟩ ((le_max_right _ _).trans_lt hm) hji hb

theorem packetTail.proper {hi : ∃ t, t < i} {hs : Antitone S}
    (hx : ∀ n, i ∈ StrictLimitPoints (S n ∩ A)) :
    (packetTail S A i hi hs).IsProper := by
  rintro ⟨n,t,ht,h⟩
  obtain ⟨j,hj,hjt,hji⟩ := (hx n).2 t ht
  exact h j hj hjt hji trivial

theorem packetTail.laws {hi : ∃ t, t < i} {hs : Antitone S}
    (hU : U.IsUltrafilterDual) (hl : (packetTail S A i hi hs).Le U) (n : ℕ) :
    CutLaw (S n ∩ A) i U := by
  refine ⟨hU,hl _ ⟨n,hi.choose,hi.choose_spec,?_⟩,fun t ht => hl _ ⟨n,t,ht,?_⟩⟩
  · exact fun _ hj _ hji hn => hn ⟨hj,hji⟩
  exact fun _ _ hj _ hn => hn hj

end InfinitaryCombinatorics.PCF

/-!
# Transferring packet labels through one and the same cut law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

theorem StationaryPackets.select (h : StationaryPackets k B E S p q ε)
    (hU : ∀ n, CutLaw (S n) i U) (hj : j ∈ E ∩ Ioi ε) (hji : j < i) (n : ℕ) :
    ∃ m ≥ p n, m ≤ q n ∧ U.Eventually fun t => (j,p n+1) ∈ B (finStep (k t) (m+1)) := by
  obtain ⟨m,hm,he⟩ := (hU n).ultra.exists_eventually_of_finset_cover
    (P := fun m t => (j,p n+1) ∈ B (finStep (k t) (m+1))) (Finset.Icc (p n) (q n))
      (U.eventually_mono (U.eventually_and (hU n).sites ((hU n).finalSeg j hji)) (by
        intro t ht
        obtain ⟨m,hm,hm',hx⟩ := h.packet n t ht.1.1 j hj.1 hj.2 ht.2
        exact ⟨m,Finset.mem_Icc.mpr ⟨hm,hm'⟩,hx⟩))
  exact ⟨m,(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2,he⟩

theorem StationaryPackets.capture (h : StationaryPackets k B E S p q ε)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B)
    (hU : ∀ n, CutLaw (S n) i U) (hj : j ∈ E ∩ Ioi ε) (hji : j < i)
    (ht : ∀ m ≥ d, U.Eventually fun t => (t,m+1) ∈ B τ) : (j,0) ∈ B τ := by
  apply ((hB.closed _).subset : pcfClosure (rowArray k) (B τ) ⊆ _)
  apply omegaStep_support (hk j) (rowArray_regular hk) (hw j) (r := fun n => (j,n+1)) (fun _ => rfl)
  intro n
  let b := max d n
  obtain ⟨m,hm,_,he⟩ := h.select hU hj hji b
  refine ⟨p b,(le_max_right d n).trans (h.rise b),?_⟩
  have hl := ht m (((le_max_left d n).trans (h.rise b)).trans hm)
  by_contra hno
  exact (hU 0).ultra.1.not_eventually_false
    (U.eventually_mono (U.eventually_and he hl) fun t h' =>
      hno (hB.transitive τ (t,m+1) h'.2 h'.1))

theorem StationaryPackets.maximum (h : StationaryPackets k B E S p q ε)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hP : TracePlateau k μ B T d) (hs : S 0 ⊆ T)
    (hU : ∀ n, CutLaw (S n) i U) (hi : ε < i)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    PrefixTop k (E ∩ Ioi ε) i τ := by
  have hu := (hU 0).enlarge (h.sub 0)
  have hcut : CutLaw (E ∩ Ioi ε) i U :=
    ⟨hu.ultra,U.eventually_mono (U.eventually_and hu.sites (hu.finalSeg ε hi))
      (fun _ hj => ⟨⟨hj.1.1,hj.2⟩,hj.1.2⟩),hu.finalSeg⟩
  have hv := terminal_generator_large hk hp hB hu.ultra ht
  refine hcut.prefix_top hk hp hB ht fun j hj hji =>
    h.capture (d := d) hk hw hB hU hj hji fun m hm => ?_
  exact U.eventually_mono (U.eventually_and (hU 0).sites hv) fun t ht' =>
    hB.transitive τ (t,0) ht'.2 (hP.tail t (hs ht'.1.1) m hm)

end InfinitaryCombinatorics.PCF

/-!
# Excluding packet targets at different heights

The source is at row n and the recipient at row s ≥ n. We use pp
only at named blocks; the terminal value need only miss the named
block ends in the particular finite run under consideration.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

theorem HeightTrap.skew_exclusion
    (h : HeightTrap (rowArray k) (fun i n => (i,n+1)) U B τ)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : τ.IsRegular) (i : Point δ) (a : ℕ)
    (hmiss : ∀ b < a, ∀ t, omegaStep (k t) = omegaStep (omegaStep^[b] (k i)) →
      Order.succ (omegaStep (k t)) ≠ τ) :
    U.Eventually fun j => ∃ d : ℕ, ∀ n ≥ d, ∀ s ≥ n, ∀ t, k i ≤ k t →
      finStep (k t) (s+1) ≤ τ → (j,n+1) ∈ B (finStep (k t) (s+1)) →
      omegaStep^[a] (k i) ≤ k t := by
  induction a with
  | zero => exact U.eventually_of_forall fun _ => ⟨0,fun _ _ _ _ _ ht _ _ => ht⟩
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    let α := omegaStep^[a] (k i)
    have hα := (hk i).trans (le_iterate_omegaStep (k i) a)
    have prev := ih fun b hb => hmiss b (Nat.lt_succ_of_lt hb)
    have hexcluded : U.Eventually fun j => ∃ d : ℕ, ∀ n ≥ d, ∀ s ≥ n, ∀ t,
        finStep (k t) (s+1) ≤ τ → (j,n+1) ∈ B (finStep (k t) (s+1)) →
        omegaStep (k t) ≠ omegaStep α := by
      by_cases hx : ∃ x, omegaStep (k x) = omegaStep α
      · obtain ⟨x,hx⟩ := hx
        rw [← hx]
        have hs := omegaStep_singular (hk x)
        rcases lt_or_gt_of_ne (hmiss a (Nat.lt_succ_self _) x hx) with hlt|hlt
        · obtain ⟨ξ,hξ,he⟩ := (h.generates.generates _).tail_of_minimal_pp
            hs h.regular h.prog (hw x)
          obtain ⟨m,hm⟩ := uniform_finStep_cross ξ
          apply U.eventually_mono (h.avoid _ hlt)
          rintro j ⟨d,hd⟩
          refine ⟨max m d,fun n hn s hsn t _ hmem ht => ?_⟩
          have high : (t,s+1) ∈ B (Order.succ (omegaStep (k x))) := he (t,s+1)
            (hm s (((le_max_left _ _).trans hn).trans hsn) _ (hξ.trans_eq ht.symm))
            ((finStep_lt_omegaStep _ _).trans_eq ht)
          exact hd n ((le_max_right _ _).trans hn) (h.generates.transitive _ _ high hmem)
        have low : τ < omegaStep (k x) :=
          lt_of_le_of_ne (Order.lt_succ_iff.mp hlt) fun he => hs.not_isRegular (he ▸ hr)
        obtain ⟨m,hm⟩ := uniform_finStep_cross τ
        exact U.eventually_of_forall fun _ =>
          ⟨m,fun _ hn s hsn _ ht _ he =>
            ht.not_gt (hm s (hn.trans hsn) _ (low.trans_eq he.symm))⟩
      exact U.eventually_of_forall fun _ => ⟨0,fun _ _ _ _ t _ _ he => hx ⟨t,he⟩⟩
    apply U.eventually_mono (U.eventually_and prev hexcluded)
    rintro j ⟨⟨d,hd⟩,⟨r,hh⟩⟩
    refine ⟨max d r,fun n hn s hsn t ht hv hb => le_of_not_gt fun hlt => ?_⟩
    have hbase : α ≤ k t := hd n ((le_max_left _ _).trans hn) s hsn t ht hv hb
    exact hh n ((le_max_right _ _).trans hn) s hsn t hv hb
      (le_antisymm (omegaStep_le hlt (omegaStep_singular hα)) (omegaStep_monotone hbase))

end InfinitaryCombinatorics.PCF

/-!
# Reading actual finite-row ultrapowers on the terminal ultrafilter
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

theorem StationaryPackets.read (h : StationaryPackets k B E S p q ε)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hP : TracePlateau k μ B T d) (hs : S 0 ⊆ T)
    (hU : ∀ n, CutLaw (S n) i U) (hj : j ∈ E ∩ Ioi ε) (hji : j < i)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (n : ℕ) (hn : d ≤ n) :
    ∃ m ≥ p n, m ≤ q n ∧ ∃ ν ≤ τ,
      HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length ν) ∧
        (j,p n+1) ∈ B ν := by
  obtain ⟨m,hm,hq,he⟩ := h.select hU hj hji n
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun t => finStep_regular (hk t) m) (hU 0).ultra
  have hl := hP.pure_le_terminal hk hp hB ((hU 0).enlarge hs) ht
    ((hn.trans (h.rise n)).trans hm) hv
  refine ⟨m,hm,hq,ν,hl,hv,?_⟩
  have hm' := pairedRow_generator hk hp hB (hU 0).ultra hv
  by_contra hn'
  exact (hU 0).ultra.1.not_eventually_false
    (U.eventually_mono (U.eventually_and he hm') fun t ht' =>
      hn' (hB.transitive ν (t,m+1) ht'.2 ht'.1))

def WindowExits (k : Point δ → Cardinal.{u}) (U : Ideal (Point δ)) (i : Point δ)
    (p q : ℕ → ℕ) (τ : Cardinal.{u}) (a : ℕ) : Prop :=
  ∃ b, ∀ n ≥ b, ∃ m ≥ p n, m ≤ q n ∧ ∃ ν ≤ τ,
    HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length ν) ∧
      finStep (omegaStep^[a] (k i)) (m+1) ≤ ν

end InfinitaryCombinatorics.PCF

/-!
# Passing a finite run of blocks on the same law

There is no cofinality hypothesis on i. A single earlier marker
from U works throughout the tail of windows for a prescribed block
run. It can depend on the run, unlike U and the windows.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

theorem StationaryPackets.exits (h : StationaryPackets k B E S p q ε)
    (hm : μ.IsSingular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hP : TracePlateau k μ B T d) (hs : S 0 ⊆ T)
    (hU : ∀ n, CutLaw (S n) i U) (hi : ε < i) (hχ : (k i).IsSingular)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (a : ℕ) (hb : τ < μ ∨ omegaStep^[a] (k i) < μ)
    (hmiss : ∀ b < a, ∀ t, omegaStep (k t) = omegaStep (omegaStep^[b] (k i)) →
      Order.succ (omegaStep (k t)) ≠ τ) : WindowExits k U i p q τ a := by
  have hu := (hU 0).enlarge hs
  obtain ⟨ρ,hr,hρ⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular hk (t,0)) hu.ultra
  have hτ : τ.IsRegular := unique_tcf _ hρ ht ▸ hr
  have hex := (raw_height_trap hk hp hw hB hu.ultra ht).skew_exclusion hk hw hτ i a hmiss
  have lim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hu.strict_limit)
  by_contra hno
  apply hu.ultra.1.not_eventually_false
  apply U.eventually_mono (U.eventually_and (U.eventually_and (hU 0).sites
    (hu.finalSeg ε hi)) hex)
  rintro j ⟨⟨⟨hj,hji⟩,hl⟩,b,hj'⟩
  apply hno
  refine ⟨max d b,fun n hn => ?_⟩
  obtain ⟨m,hpm,hmq,ν,hle,hν,hy⟩ := h.read hk hp hB hP hs hU
    ⟨h.sub 0 hj,hl⟩ hji ht n ((le_max_left _ _).trans hn)
  refine ⟨m,hpm,hmq,ν,hle,hν,?_⟩
  by_cases hv : ν < μ
  · obtain ⟨t,hf⟩ := hP.rows m ν hv ⟨U,hu.ultra,fun hsmall =>
      (hu.ultra.small_iff_not_eventually _).mp hsmall
        (U.eventually_mono hu.sites fun _ hsite => hsite.1),hν⟩
    change finStep (k t) (m+1) = ν at hf
    have hlo := hu.lower hc hg lim hχ (fun j => finStep_regular (hk j) m)
      (fun _ => lt_finStep_succ _ m) hν
    have hti : k i ≤ k t := le_of_not_gt fun hti =>
      (finStep_lt hti hχ (m+1)).not_ge (hlo.le.trans_eq hf.symm)
    have hb' := hj' (p n) (((le_max_right d b).trans hn).trans (h.rise n))
      m hpm t hti (hf.trans_le hle) (hf.symm ▸ hy)
    exact ((finStep_strictMono_base _).monotone hb').trans_eq hf
  exact (finStep_lt (hb.resolve_left (fun he => hv (hle.trans_lt he))) hm _).le.trans
    (le_of_not_gt hv)

end InfinitaryCombinatorics.PCF

/-!
# Synchronizing jumps at arbitrary limit cuts

The terminal ultrafilter is unchanged over all finite block
tests. In the missing-value case this forces the full omega-square
gap even at cuts of countable cofinality.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

theorem WindowExits.threshold {a : ℕ} (h : WindowExits k U i p q τ a) :
    omegaStep^[a] (k i) < τ := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨m,_,_,ν,hle,_,hlo⟩ := hb b le_rfl
  exact (lt_finStep_succ _ m).trans_le (hlo.trans hle)

theorem StationaryPackets.initial_exit (h : StationaryPackets k B E S p q ε)
    (hm : μ.IsSingular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hP : TracePlateau k μ B T d) (hs : S 0 ⊆ T)
    (hU : ∀ n, CutLaw (S n) i U) (hi : ε < i) (hχ : (k i).IsSingular)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hb : omegaStep (k i) < μ) (hg' : horizontalRow k 0 i < τ) :
    WindowExits k U i p q τ 1 := by
  apply h.exits hm hk hp hg hc hw hB hP hs hU hi hχ ht 1 (Or.inr hb)
  intro b hl t he heq
  have : b = 0 := by omega
  subst b
  exact hg'.ne ((congrArg Order.succ he).symm.trans heq)

theorem StationaryPackets.square_exit (h : StationaryPackets k B E S p q ε)
    (hm : μ.IsSingular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hP : TracePlateau k μ B T d) (hs : S 0 ⊆ T)
    (hU : ∀ n, CutLaw (S n) i U) (hi : ε < i) (hχ : (k i).IsSingular)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hlt : τ < μ) (hn : τ ∉ range (horizontalRow k 0)) :
    omegaSquareStep (k i) < τ ∧ ∀ a, WindowExits k U i p q τ a := by
  have hall (a) := h.exits hm hk hp hg hc hw hB hP hs hU hi hχ ht a (Or.inl hlt)
    (fun _ _ t _ he => hn ⟨t,he⟩)
  refine ⟨?_,hall⟩
  obtain ⟨ν,hν,hν'⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular hk (t,0)) (hU 0).ultra
  have hτ : τ.IsRegular := unique_tcf _ hν' ht ▸ hν
  have hω : ℵ₀ < τ := (hk i).trans_lt (hall 0).threshold
  let a (m : ULift.{u} ℕ) := omegaStep^[m.down] (k i)
  have hsup : (⨆ m, a m) < τ := iSup_lt_of_lt_cof_ord
    (by simpa only [mk_uLift,mk_nat,lift_aleph0,hτ.cof_ord] using hω)
    (fun m => (hall m.down).threshold)
  exact lt_of_le_of_lt (ciSup_le fun n =>
    le_ciSup (f := a) Cardinal.bddAbove_of_small (ULift.up n)) hsup

end InfinitaryCombinatorics.PCF

/-!
# The prefix maximum is true on one nested tail ideal

For every extension of the actual nested ideal we get the
same terminal value, with the same source and output windows.
No countable intersection of stationary sets is required.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

def CoherentAt (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (E T : Set (Point δ)) (S : ℕ → Set (Point δ)) (p q : ℕ → ℕ)
    (ε : Point δ) (A : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) : Prop :=
  ∃ hi : ∃ t, t < i, ∃ hs : Antitone S,
    let J := packetTail S A i hi hs
    J.IsProper ∧ PrefixTop k (E ∩ Ioi ε) i τ ∧
      HasTrueCofinality (frame (horizontalRow k 0) J) (length τ) ∧
      ∀ U : Ideal (Point δ), U.IsUltrafilterDual → J.Le U →
        CutLaw (T ∩ A) i U ∧ HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) ∧
        (horizontalRow k 0 i < τ → WindowExits k U i p q τ 1) ∧
        (τ < μ → τ ∉ range (horizontalRow k 0) →
          omegaSquareStep (k i) < τ ∧ ∀ a, WindowExits k U i p q τ a)

theorem StationaryPackets.coherent (h : StationaryPackets k B E S p q ε)
    (hm : μ.IsSingular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hP : TracePlateau k μ B T d) (hs : S 0 ⊆ T)
    (hi : ε < i) (hχ : (k i).IsSingular) (hb : omegaStep (k i) < μ)
    (hx : ∀ n, i ∈ StrictLimitPoints (S n ∩ A)) :
    ∃ τ, CoherentAt k μ E T S p q ε A i τ := by
  let hi' : ∃ t, t < i := ⟨ε,hi⟩
  let J := packetTail S A i hi' h.nested
  have hJ : J.IsProper := packetTail.proper hx
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  have hp' (j) := (hp j).trans (base_lt_horizontalRow k 0 j)
  have hlaw (U : Ideal (Point δ)) (hU : U.IsUltrafilterDual) (hl : J.Le U) (n) :
      CutLaw (S n) i U := (packetTail.laws hU hl n).enlarge inter_subset_left
  obtain ⟨V,hV,hle⟩ := exists_ultrafilterDual_ideal_extending _ hJ
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed hr hV
  have htop := h.maximum hk hp hw hB hP hs (hlaw V hV hle) hi ht
  have same (U : Ideal (Point δ)) (hU : U.IsUltrafilterDual) (hl : J.Le U) :
      HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) := by
    obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed hr hU
    have he := (h.maximum hk hp hw hB hP hs (hlaw U hU hl) hi hv).unique htop
    exact he ▸ hv
  refine ⟨τ,hi',h.nested,hJ,htop,tcf_of_all_extensions hr hp' hJ same,?_⟩
  intro U hu hl
  have hU := hlaw U hu hl
  have hτ := same U hu hl
  exact ⟨(packetTail.laws hu hl 0).enlarge (fun _ hj => ⟨hs hj.1,hj.2⟩),hτ,
    h.initial_exit hm hk hp hg hc hw hB hP hs hU hi hχ hτ hb,
    h.square_exit hm hk hp hg hc hw hB hP hs hU hi hχ hτ⟩

end InfinitaryCombinatorics.PCF

/-!
# Persistence under every subsequent club restriction

The descending sequence of stationary tests and their windows
are fixed before selecting the club A. The witnessing club of cuts
can then depend on A.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

def PacketClubSystem (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (E T : Set (Point δ)) (S : ℕ → Set (Point δ)) (p q : ℕ → ℕ)
    (ε : Point δ) : Prop :=
  ∀ A : Set (Point δ), IsClub A → ∃ D ⊆ A, IsClub D ∧
    (∀ i ∈ D, ∃ τ, CoherentAt k μ E T S p q ε A i τ) ∧
    PcfProject.Stationary {i ∈ D | ∃ τ, omegaStep (omegaStep (k i)) < τ ∧
      CoherentAt k μ E T S p q ε A i τ}

theorem StationaryPackets.club_system (h : StationaryPackets k B E S p q ε)
    (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hP : TracePlateau k μ B T d) (hs : S 0 ⊆ T)
    (hbad : ¬ OmegaOneClub k μ) :
    PacketClubSystem k μ E T S p q ε := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  intro A hA
  obtain ⟨u,hu'⟩ := exists_gt ε
  have ha (n) := strictLimitPoints_isClub hcf
    (stationary_isCofinal (stationary_inter_isClub hcf (h.stationary n) hA))
  let D := A ∩ (Ici u ∩ ⋂ n, StrictLimitPoints (S n ∩ A))
  have hD : IsClub D := hA.inter hcf
    ((PcfProject.isClub_Ici u).inter hcf (IsClub.iInter hcf hω ha))
  have hv (i) (hi : i ∈ D) : ∃ τ, CoherentAt k μ E T S p q ε A i τ := by
    have hx := mem_iInter.mp hi.2.2
    have hχ := hc.singular hg (isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ _) (hx 0))) hu (hk i)
    obtain ⟨t,hit⟩ := exists_gt i
    obtain ⟨j,hj,htj⟩ := stationary_isCofinal hP.stationary t
    have hμ := (omegaStep_le (hg (hit.trans_le htj)) (hP.singular j hj)).trans_lt (hb j)
    exact h.coherent hm (fun t => (hu.trans (hk t)).le)
      (fun t => (mk_ord_toType δ).trans_lt (hk t)) hg hc hw hB hP hs
      (hu'.trans_le hi.2.1) hχ hμ hx
  refine ⟨D,inter_subset_left,hD,hv,?_⟩
  have hstat : PcfProject.Stationary (E ∩ Ioi ε) :=
    stationary_mono (show S 0 ∩ Ici u ⊆ E ∩ Ioi ε from
      fun _ hj => ⟨h.sub 0 hj.1,hu'.trans_le hj.2⟩)
      (stationary_inter_isClub hcf (h.stationary 0) (PcfProject.isClub_Ici u))
  refine stationary_mono ?_ (stationary_inter_isClub hcf
    (hf.stationary_terminal_jumps hm hd hu hk hb hg hc he hw hstat hbad) hD)
  rintro i ⟨⟨_,V,hl,ν,hν,hval⟩,hi⟩
  obtain ⟨τ,hτ⟩ := hv i hi
  have hc' := hτ
  obtain ⟨_,_,_,htop,_,_⟩ := hc'
  exact ⟨hi,τ,hν.trans_le (htop.2 _ (hl.on_prefix hval)),hτ⟩

end InfinitaryCombinatorics.PCF

/-!
# All late rows escape or one nested tail system synchronizes jumps

A necessary alternative for failure of Gitik–Schindler–Shelah
Theorem 2.7. The first case need not have a common ultrafilter.
The second uses a single family of windows even after further
club restriction, not an intersection of stationary sets.
Neither alternative is excluded.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

theorem FiniteRowClub.coherent_jump_alternative (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hA : IsClub A) :
    ∃ C ⊆ A, IsClub C ∧ ∃ B E d, E ⊆ C ∧ JechSystem (rowArray k) B ∧
      TracePlateau k μ B E d ∧
      ((∃ a, PcfProject.Stationary {i ∈ E | FullRowExit k C i a}) ∨
        ∃ S p q ε, (∀ n, S n ⊆ E) ∧ StationaryPackets k B C S p q ε ∧
          PacketClubSystem k μ C E S p q ε) := by
  obtain ⟨F,hF,D,B',P,r,f,h⟩ := hf.receiver_data hm hd hu hk hb hg hc hw hA
  have hs := h.levels.level 0
  have hsub := h.levels.below 0
  refine ⟨F,hF,h.ambient,B',P 0,r 0,hsub,h.system,hs,?_⟩
  rcases hs.frequent_or_all hm hd hu hk hb hg hc h.system h.rows with hx|hx
  · obtain ⟨L,p',q',b,hL,hst⟩ := stationary_packet_chain hd hu hsub hx
    exact Or.inr ⟨L,p',q',b,hL,hst,
      hst.club_system hf hm hd hu hk hb hg hc he hw h.system hs (hL 0) hbad⟩
  exact Or.inl hx

end InfinitaryCombinatorics.PCF
