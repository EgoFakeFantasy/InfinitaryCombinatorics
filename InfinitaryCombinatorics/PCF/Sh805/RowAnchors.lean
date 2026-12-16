import InfinitaryCombinatorics.PCF.Sh805.TerminalJumps

/-!
# Simultaneous finite-row tests at a fixed earlier point

A single tail law transfers each positive row into the same system of
generators. The reflected anchor does not depend on the row number.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section PlateauComparison

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

theorem TracePlateau.pure_le_terminal (h : TracePlateau k μ B E d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hU : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    {m : ℕ} (hm : d ≤ m)
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length ν)) :
    ν ≤ τ := by
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  have hp' (j) := (hp j).trans (base_lt_horizontalRow k 0 j)
  have hg := (hB.generates τ).comap (fun j => (j,0)) (rowArray_regular hk) hp'
  have he : U.Eventually (fun j => (j,0) ∈ B τ) :=
    (hU.ultra.small_or_compl_small _).resolve_left (ultra_generator hr hp' hg hU.ultra ht)
  exact pairedRow_le_of_generator hk hp hB hU.ultra hv
    (U.eventually_mono (U.eventually_and hU.sites he) fun j hj =>
      hB.transitive _ (j,0) hj.2 (h.tail j hj.1.1 m hm))

end PlateauComparison

section ReceiverClub

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

theorem terminal_le_of_mem (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (he : U.Eventually fun j => (j,0) ∈ B ν) : τ ≤ ν := by
  let z (j : Point δ) := (j,0)
  have hp' (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨j,_|n⟩
    · exact (hp j).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp j).trans (lt_finStep_succ _ n)
  exact hB.tcf_le_of_mem (hu.pushforward z)
    ((readout_tcf_iff z (rowArray_regular hk) hp' hu τ).mpr ht) he

end ReceiverClub

section ActualReceivers

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}
variable {f : ℕ → ℕ}

theorem CutLaw.enlarge (h : CutLaw C i U) (hs : C ⊆ E) : CutLaw E i U :=
  ⟨h.ultra,U.eventually_mono h.sites (fun _ hj => ⟨hs hj.1,hj.2⟩),h.finalSeg⟩

end ActualReceivers

section TerminalFission

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

theorem CutLaw.strict_limit (h : CutLaw E i U) : i ∈ StrictLimitPoints E := by
  have hlt : ∃ j, j < i := by
    by_contra hn
    exact h.ultra.1.not_eventually_of_forall_not (fun j hj => hn ⟨j,hj.2⟩) h.sites
  exact h.accumulates hlt (U.eventually_mono h.sites fun _ hj => hj.1)

end TerminalFission

section PureTailSites

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

def TrueRowsAt (k : Point δ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (C : Set (Point δ))
    (i j : Point δ) (N : ℕ) : Prop :=
  ∃ U, CutLaw C i U ∧ ∀ n ≤ N, ∃ ν,
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) ∧
      (j,n+1) ∈ B ν

theorem true_rows_on_tail (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hi : ∃ t, t < i) (N : ℕ) :
    ∃ ε < i, ∀ j ∈ C, ε < j → j < i → TrueRowsAt k B C i j N := by
  let X := {j | j ∈ C ∧ j < i ∧ ¬ TrueRowsAt k B C i j N}
  by_contra h
  have hl : i ∈ StrictLimitPoints X := by
    refine ⟨hi,fun t ht => ?_⟩
    by_contra hn
    apply h
    exact ⟨t,ht,fun j hj htj hji => Classical.byContradiction fun hm =>
      hn ⟨j,⟨hj,hji,hm⟩,htj,hji⟩⟩
  obtain ⟨W,hw,hle⟩ := exists_ultrafilterDual_ideal_extending _ (strict_cut_proper hl)
  obtain ⟨hcut,hX⟩ := cutWindow.law hw hle (C := C) (fun _ hj => ⟨hj.1,hj.2.1⟩)
  choose f _ ht using fun n => ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun j => finStep_regular (hk j) n) hw
  have hall (r : ℕ) : W.Eventually fun j => ∀ n ≤ r, (j,n+1) ∈ B (f n) := by
    induction r with
    | zero =>
      exact W.eventually_mono (pairedRow_generator hk hp hB hw (ht 0))
        (fun _ hj n hn => (Nat.eq_zero_of_le_zero hn).symm ▸ hj)
    | succ r ih =>
      apply W.eventually_mono (W.eventually_and ih (pairedRow_generator hk hp hB hw (ht (r+1))))
      intro j hj n hn
      rcases hn.eq_or_lt with h'|h'
      · exact h'.symm ▸ hj.2
      exact hj.1 n (Nat.le_of_lt_succ h')
  exact hw.1.not_eventually_false
    (W.eventually_mono (W.eventually_and hX (hall N))
      fun _ hj => hj.1.2.2 ⟨W,hcut,fun n hn => ⟨_,ht n,hj.2 n hn⟩⟩)

end PureTailSites

section TrueRowCover

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

def RowAnchor (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (j : Point δ) (U : Ideal (Point δ)) : Prop :=
  ∀ n : ℕ, ∀ γ < μ, (U.Eventually fun t => (t,n+1) ∈ B γ) → (j,n+1) ∈ B γ

def TrueRowsBelow (k : Point δ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (C : Set (Point δ))
    (i j : Point δ) : Prop :=
  j < i ∧ ∀ N : ℕ, ∀ z < i, ∃ t, z < t ∧ t < i ∧ TrueRowsAt k B C t j N

theorem stationary_true_rows (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hB : JechSystem (rowArray k) B) (hC : PcfProject.Stationary C) (N : ℕ) :
    ∃ T : Set (Point δ), PcfProject.Stationary T ∧ ∃ ε, ∀ t ∈ T,
      ∀ j ∈ C, ε < j → j < t → TrueRowsAt k B C t j N := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ := ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  have hstat := isClub_stationary hcf
    (strictLimitPoints_isClub hcf (stationary_isCofinal hC))
  choose! f hf hrows using fun i (hi : i ∈ StrictLimitPoints C) =>
    true_rows_on_tail (C := C) (fun x => (hu.trans (hk x)).le)
      (fun x => (mk_ord_toType δ).trans_lt (hk x)) hB hi.1 N
  obtain ⟨z,S',hs,hs',hz⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
    hcf (smallInitialSegments_ord_toType_of_isRegular hd) hstat (f := f) hf
  refine ⟨S',hs',z,fun t ht => ?_⟩
  rw [← show f t = z from hz ht]
  exact hrows t (hs ht)

theorem club_true_rows (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hB : JechSystem (rowArray k) B) (hC : PcfProject.Stationary C) :
    ∃ D : Set (Point δ), IsClub D ∧ ∀ i ∈ D, ∀ j ∈ C ∩ D, j < i →
      TrueRowsBelow k B C i j := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose E hE e he using stationary_true_rows hd hu hk hB hC
  choose a ha using fun n => exists_gt (e n)
  let Z n := StrictLimitPoints (E n) ∩ Ici (a n)
  have hz n : IsClub (Z n) := (strictLimitPoints_isClub hcf
    (stationary_isCofinal (hE n))).inter hcf (PcfProject.isClub_Ici _)
  refine ⟨⋂ n, Z n,IsClub.iInter hcf hω hz,fun i hi j hj hji => ⟨hji,?_⟩⟩
  intro N t ht
  obtain ⟨l,hl,hmax,hli⟩ := (mem_iInter.mp hi N).1.2 (max j t) (max_lt hji ht)
  exact ⟨l,(le_max_right _ _).trans_lt hmax,hli,
    he N _ hl _ hj.1 ((ha N).trans_le (mem_iInter.mp hj.2 N).2)
      ((le_max_left _ _).trans_lt hmax)⟩

end TrueRowCover

section PureCoverReflection

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem row_cover_reflect (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (hr : ∀ τ < μ, OnSupport (fun t => finStep (k t) (n+1)) C τ →
      τ ∈ range (fun t => finStep (k t) (n+1)))
    (hu : CutLaw C i U) (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U)
      (length ν)) (hj : (j,n+1) ∈ B ν)
    (hγ : γ < μ) (he : U.Eventually fun t => (t,n+1) ∈ B γ) :
    (j,n+1) ∈ B γ := by
  have hν := (pairedRow_le_of_generator hk hp hB hu.ultra ht he).trans_lt hγ
  obtain ⟨s,hs⟩ := hr _ hν ⟨U,hu.ultra,fun hn =>
    (hu.ultra.small_iff_not_eventually _).mp hn
      (U.eventually_mono hu.sites fun _ h => h.1),ht⟩
  have hs' : rowArray k (s,n+1) = ν := hs
  have hm : (s,n+1) ∈ B γ := by
    apply ((hB.closed _).subset : pcfClosure (rowArray k) (B γ) ⊆ _)
    change OnSupport (rowArray k) (B γ) (rowArray k (s,n+1))
    rw [hs']
    have hw := hu.ultra.pushforward (fun t => (t,n+1))
    exact ⟨_,hw,fun hn => (hw.small_iff_not_eventually _).mp hn he,
      (raw_height_iff hk hp hu.ultra (fun _ => n) ν).mpr ht⟩
  apply hB.transitive _ (s,n+1) hm
  rw [hs']
  exact hj

end PureCoverReflection

section UniformPureReflection

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem TrueRowsBelow.anchor (h : TrueRowsBelow k B C i j)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (hr : ∀ n : ℕ, ∀ τ < μ, OnSupport (fun t => finStep (k t) (n+1)) C τ →
      τ ∈ range (fun t => finStep (k t) (n+1))) :
    ∃ U, CutLaw C i U ∧ RowAnchor μ B j U := by
  classical
  let K := {z : ℕ × Cardinal.{u} // z.2 < μ ∧ (j,z.1+1) ∉ B z.2}
  let P (z : K) (l : Point δ) := (l,z.val.1+1) ∈ B z.val.2
  let J := cutWindow (C ∩ Iio i) i ⟨j,h.1⟩
  have hf (s : Finset K) : (J.extendBy (finitePredicateUnion P s)).IsProper := by
    rw [Ideal.extendBy_isProper_iff_not_eventually]
    rintro ⟨z,hz,hw⟩
    let N := s.sup (fun x => x.val.1)
    obtain ⟨t,hzt,hti,W,hW,hv⟩ := h.2 N z hz
    have hc : W.Eventually (finitePredicateUnion P s) := by
      apply W.eventually_mono (W.eventually_and hW.sites (hW.finalSeg z hzt))
      rintro l ⟨⟨hl,hlt⟩,hzl⟩
      exact not_not.mp (hw l ⟨hl,lt_trans hlt hti⟩ hzl)
    obtain ⟨x,hx,hc'⟩ := hW.ultra.exists_eventually_of_finset_cover (P := P) s hc
    obtain ⟨ν,hν,hj⟩ := hv x.val.1 (Finset.le_sup (f := fun z : K => z.val.1) hx)
    exact x.property.2 (row_cover_reflect hk hp hB (hr x.val.1) hW hν hj x.property.1 hc')
  obtain ⟨W,hw,hle,hsm⟩ := exists_ultrafilterDual_ideal_extending_family J P hf
  refine ⟨W,(cutWindow.law hw hle (C := C) (fun _ ht => ht)).1,?_⟩
  intro n γ hγ he
  by_contra hn
  exact (hw.small_iff_not_eventually _).mp (hsm ⟨(n,γ),hγ,hn⟩) he

end UniformPureReflection

section ReflectedRowClub

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem row_anchor_club (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hB : JechSystem (rowArray k) B) (hC : PcfProject.Stationary C)
    (hr : ∀ n : ℕ, ∀ τ < μ, OnSupport (fun t => finStep (k t) (n+1)) C τ →
      τ ∈ range (fun t => finStep (k t) (n+1))) :
    ∃ D : Set (Point δ), IsClub D ∧ ∀ i ∈ D, ∀ j ∈ C ∩ D, j < i →
      ∃ U, CutLaw C i U ∧ RowAnchor μ B j U := by
  obtain ⟨Y,hY,hy⟩ := club_true_rows hd hu hk hB hC
  refine ⟨Y,hY,fun i hi j hj hji => ?_⟩
  exact (hy _ hi _ hj hji).anchor (fun t => (hu.trans (hk t)).le)
    (fun t => (mk_ord_toType δ).trans_lt (hk t)) hB hr

theorem RowAnchor.at_value (h : RowAnchor μ B j U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν))
    (hl : ν < μ) : (j,n+1) ∈ B ν :=
  h n _ hl (pairedRow_generator hk hp hB hu ht)

end ReflectedRowClub

section ReflectedTerminalCover

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem missing_pure_tail (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hn : (j,0) ∉ B γ) :
    ∃ a, ∀ n ≥ a, (j,n+1) ∉ B γ := by
  by_contra! h
  apply hn
  rw [← hB.closed γ]
  exact omegaStep_support (hk j) (rowArray_regular hk) (hw j)
    (r := fun n => (j,n+1)) (fun _ => rfl) h

end ReflectedTerminalCover

end InfinitaryCombinatorics.PCF
