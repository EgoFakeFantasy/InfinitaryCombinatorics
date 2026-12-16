import InfinitaryCombinatorics.PCF.RowCut
import InfinitaryCombinatorics.PCF.Sh805.CoincidenceClub

/-!
# One omitted terminal forces all sufficiently late tests

Transitivity transfers a *single* missed site to every terminal
coordinate in the same generator above that site. The starting
level of the jumps is fixed by the omitted site, not chosen anew
at each coordinate. No countable completeness of the law is used.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

/-- Actual missing label at a tail law; the support is supplied separately. -/
structure TerminalDefect (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (U : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop where
  below : τ < μ
  missing : τ ∉ range (horizontalRow k 0)
  value : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)

theorem terminal_generator_large (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    U.Eventually fun j => (j,0) ∈ B τ := by
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  have hp' (j) := (hp j).trans (base_lt_horizontalRow k 0 j)
  have hg := (hB.generates τ).comap (fun j => (j,0)) (rowArray_regular hk) hp'
  exact (hu.small_or_compl_small _).resolve_left (ultra_generator hr hp' hg hu ht)

def OmissionSites (k : Point δ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (D : Set (Point δ))
    (l : Point δ) : Set (Point δ) :=
  {j ∈ D | l < j ∧ (l,0) ∉ B (horizontalRow k 0 j)}

theorem ReceiverTests.omission (h : ReceiverTests k B P r f D)
    (hp : Monotone P) (hl : l ∈ P d ∩ D) (hj : i ∈ OmissionSites k B D l) :
    ∀ n ≥ d, TailJumpSystem k (P (f n)) i (r (f n)) :=
  fun n hn => (h i hj.1 n).resolve_left fun ht =>
    hj.2.2 (ht.1 l ⟨hp hn hl.1,hl.2⟩ hj.2.1)

theorem CutLaw.omission (h : CutLaw D i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hl : l < i) (hn : (l,0) ∉ B τ) :
    U.Eventually (· ∈ (OmissionSites k B D l)) := by
  have he := terminal_generator_large hk hp hB h.ultra ht
  refine U.eventually_mono (U.eventually_and (U.eventually_and h.sites he)
    (h.finalSeg l hl)) (fun j hj => ⟨hj.1.1.1,hj.2,?_⟩)
  exact fun hlj => hn (hB.transitive _ (j,0) hj.1.2 hlj)

end InfinitaryCombinatorics.PCF

/-!
# Omissions which cannot be discarded by club thinning

The marker, system and containing trace are fixed before the
test club. The witnessing tail law, its cut and the missing
label may depend on that club.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

def PersistentOmission (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (D : Set (Point δ))
    (l : Point δ) : Prop :=
  ∀ A : Set (Point δ), IsClub A →
    ∃ i > l, ∃ U τ, CutLaw (D ∩ A) i U ∧ TerminalDefect k μ U τ ∧ (l,0) ∉ B τ

theorem PersistentOmission.laws (h : PersistentOmission k μ B D l)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hA : IsClub A) :
    ∃ i > l, ∃ U τ, CutLaw (OmissionSites k B D l ∩ A) i U ∧
      TerminalDefect k μ U τ ∧ (l,0) ∉ B τ := by
  obtain ⟨i,hl,U,τ,hu,ht,hn⟩ := h A hA
  have he := (hu.enlarge inter_subset_left).omission hk hp hB ht.value hl hn
  refine ⟨i,hl,U,τ,⟨hu.ultra,?_,hu.finalSeg⟩,ht,hn⟩
  exact U.eventually_mono (U.eventually_and he hu.sites) fun _ hj =>
    ⟨⟨hj.1,hj.2.1.2⟩,hj.2.2⟩

theorem PersistentOmission.stationary (h : PersistentOmission k μ B D l)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) :
    PcfProject.Stationary (OmissionSites k B D l) := by
  intro A hA
  obtain ⟨_,_,U,_,hu,_⟩ := h.laws hk hp hB hA
  by_contra hn
  exact hu.ultra.1.not_eventually_of_forall_not (fun j hj => hn ⟨j,hj.1⟩) hu.sites

end InfinitaryCombinatorics.PCF

/-!
# Normal thinning for the full family of terminal omissions

A separate club may exclude witnesses at each nonpersistent
marker. Their diagonal intersection suffices: the law at i
contains every final segment below i.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

theorem simultaneous_omissions (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hD : IsClub D)
    (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) :
    ∃ E ⊆ D, IsClub E ∧ ∀ i U τ, CutLaw E i U → TerminalDefect k μ U τ →
      ∀ l < i, (l,0) ∉ B τ → PersistentOmission k μ B D l := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hc := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  have aux (l : Point δ) : ∃ A : Set (Point δ), IsClub A ∧
      (∀ i > l, ∀ U τ, CutLaw (D ∩ A) i U → TerminalDefect k μ U τ →
        (l,0) ∉ B τ → PersistentOmission k μ B D l) := by
    by_cases hp : PersistentOmission k μ B D l
    · exact ⟨univ,IsClub.univ,fun _ _ _ _ _ _ _ => hp⟩
    unfold PersistentOmission at hp
    obtain ⟨A,hn⟩ := not_forall.mp hp
    obtain ⟨hA,hno⟩ := Classical.not_imp.mp hn
    exact ⟨A,hA,fun i hi U τ hU ht ho => (hno ⟨i,hi,U,τ,hU,ht,ho⟩).elim⟩
  choose Q hQ h using aux
  have hdi := diagonalClubHypothesis_of_small_initial_segments hc
    (smallInitialSegments_ord_toType_of_isRegular hd) Q hQ
  refine ⟨D ∩ DiagonalInter Q,inter_subset_left,hD.inter hc hdi,?_⟩
  intro i U τ hU ht l hl ho
  refine h l i hl U τ ⟨hU.ultra,?_,hU.finalSeg⟩ ht ho
  exact U.eventually_mono (U.eventually_and hU.sites (hU.finalSeg l hl)) fun j hj =>
    ⟨⟨hj.1.1.1,diagonalInter_mem hj.1.1.2 hj.2⟩,hj.1.2⟩

end InfinitaryCombinatorics.PCF

/-!
# A stationary family of robust marked traces

A countable choice of levels is made on the markers, not on the
support of an ultrafilter. Thus a single level works for stationarily
many persistent markers *and* for every later test on all of each
marked trace.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

def MarkedTrace (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (D : Set (Point δ))
    (P : ℕ → Set (Point δ)) (r f : ℕ → ℕ) (d : ℕ) (l : Point δ) : Prop :=
  l ∈ P d ∩ D ∧ PcfProject.Stationary (OmissionSites k B D l) ∧
    (∀ j ∈ OmissionSites k B D l, ∀ n ≥ d, TailJumpSystem k (P (f n)) j (r (f n))) ∧
    ∀ A : Set (Point δ), IsClub A → ∃ i > l, ∃ U τ,
      CutLaw (OmissionSites k B D l ∩ A) i U ∧ TerminalDefect k μ U τ ∧ (l,0) ∉ B τ

theorem ReceiverData.marked (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hs : PcfProject.Stationary {l ∈ D | PersistentOmission k μ B D l}) :
    ∃ d, PcfProject.Stationary {l | MarkedTrace k μ B D P r f d l} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have aux (l) : ∃ d, l ∈ D → l ∈ P d := by
    by_cases hl : l ∈ D
    · obtain ⟨d,hp⟩ := h.levels.cover l (h.sub hl)
      exact ⟨d,fun _ => hp⟩
    exact ⟨0,fun hh => (hl hh).elim⟩
  choose m hm using aux
  obtain ⟨d,W,hW,hst,he⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω m hs
  refine ⟨d,stationary_mono ?_ hst⟩
  intro l hl
  obtain ⟨hlD,hp⟩ := hW hl
  have hlp : l ∈ P d ∩ D := ⟨(show m l = d from he hl) ▸ hm l hlD,hlD⟩
  have h0 (j) := (hu.trans (hk j)).le
  have hp' (j) := (mk_ord_toType δ).trans_lt (hk j)
  exact ⟨hlp,hp.stationary h0 hp' h.system,
    fun _ hj => h.tests.omission h.levels.mono hlp hj,
    fun _ ha => hp.laws h0 hp' h.system ha⟩

end InfinitaryCombinatorics.PCF

/-!
# Lower test on a cofinal plateau

Use a further refinement only to get another actual law on the
earlier club. Its ultrafilter need not equal the original one.
No step identifies the generator systems of two refinements.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

theorem TracePlateau.at_limit (h : TracePlateau k μ B E d)
    (hm : μ.IsSingular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hb : ∀ j, k j < μ) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hB : JechSystem (rowArray k) B)
    (hi : Order.IsSuccLimit i) (hx : i ∈ StrictLimitPoints E) :
    ∃ V, CutLaw E i V ∧ ∃ ρ ≥ horizontalRow k 0 i,
      HasTrueCofinality (frame (horizontalRow k 0) V) (length ρ) := by
  have hx' : i ∈ StrictLimitPoints (E ∩ Iio i) := by
    refine ⟨hx.1,fun t ht => ?_⟩
    obtain ⟨j,hj,hjt,hji⟩ := hx.2 t ht
    exact ⟨j,⟨hj,hji⟩,hjt,hji⟩
  obtain ⟨V,hv,hl⟩ := exists_ultrafilterDual_ideal_extending _ (strict_cut_proper hx')
  obtain ⟨hcut,_⟩ := cutWindow.law (C := E) hv hl (fun _ hj => hj)
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular (fun t => (hu.trans (hk t)).le) (j,0)) hv
  exact ⟨V,hcut,ν,h.lower hm hu hk hb hg hc hB hi hcut ht,ht⟩

theorem TailJumpSystem.realized (h : TailJumpSystem k E i d) :
    ∃ V, CutLaw E i V ∧ ∃ ρ > omegaStep (omegaStep (k i)),
      HasTrueCofinality (frame (horizontalRow k 0) V) (length ρ) := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨V,hv,he⟩ := exists_ultrafilterDual_ideal_extending _ ha.proper
  exact ⟨V,hA V hv he⟩

end InfinitaryCombinatorics.PCF

/-!
# A dominant missing value on a whole prefix

The comparison is with *all* terminal laws on an ambient prefix,
including bounded pieces. The law realizing the maximum is an
original tail law on the smaller club.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

theorem ReceiverData.top_jump (h : ReceiverData k μ C D B P r f)
    (hm : μ.IsSingular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hC : C ⊆ E) (hi : i ∈ D) (hx : i ∈ StrictLimitPoints (P 0))
    (hU : CutLaw D i U) (ht : TerminalDefect k μ U τ) (hmax : PrefixTop k E i τ) :
    omegaStep (omegaStep (k i)) < τ := by
  obtain ⟨V,hv,ρ,hlo,hρ⟩ := (h.levels.level 0).at_limit hm hu hk hb hg hc h.system
    (h.limits i hi) hx
  have hle := hmax.2 ρ ((hv.enlarge ((h.levels.below 0).trans hC)).on_prefix hρ)
  have hgt := lt_of_le_of_ne (hlo.trans hle) (fun he => ht.missing ⟨i,he⟩)
  obtain ⟨d,hd⟩ := (h.linked hm hu hk hb hg hc hi hU ht.value).1 hgt
  obtain ⟨W,hw,σ,hσ,hvσ⟩ := (hd d le_rfl).realized
  exact hσ.trans_le (hmax.2 σ ((hw.enlarge ((h.levels.below _).trans hC)).on_prefix hvσ))

end InfinitaryCombinatorics.PCF

/-!
# Eliminate nonpersistent markers on a single club

If the persistent markers are nonstationary, diagonal thinning gives
an ambient club on which every missing value captures the entire
earlier prefix. A nested refinement supplies the strict two-block gap.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

def DominantTrace (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (E R : Set (Point δ)) : Prop :=
  ∀ i U τ, CutLaw R i U → TerminalDefect k μ U τ →
    (∀ l ∈ E, l < i → (l,0) ∈ B τ) ∧ PrefixTop k E i τ ∧
      omegaStep (omegaStep (k i)) < τ

theorem FiniteRowClub.dominant_of_nonstationary (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))

    (hD : IsClub D) (hB : JechSystem (rowArray k) B)
    (hn : ¬ PcfProject.Stationary {l ∈ D | PersistentOmission k μ B D l}) :
    ∃ E ⊆ D, IsClub E ∧ ∃ R ⊆ E, IsClub R ∧ DominantTrace k μ B E R := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨Q,hQD,hQ,hp⟩ := simultaneous_omissions hd hu hD k μ B
  obtain ⟨A,hA,ha⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
  let W := Q ∩ A
  have hW : IsClub W := hQ.inter hcf hA
  obtain ⟨F,hF,S,B',P',r',f',h⟩ := hf.receiver_data hm hd hu hk hb hg hc hw hW
  let Y := S ∩ StrictLimitPoints (P' 0)
  have hy : Y ⊆ W := inter_subset_left.trans (h.sub.trans hF)
  have hY : IsClub Y := h.club.inter hcf (strictLimitPoints_isClub hcf
    (stationary_isCofinal (h.levels.level 0).stationary))
  refine ⟨W,inter_subset_left.trans hQD,hW,Y,hy,hY,?_⟩
  intro i U τ hU ht
  have hi := strictLimitPoints_subset_of_dirSupClosed hY.dirSupClosed hU.strict_limit
  have cover (l) (hl : l ∈ W) (hlt : l < i) : (l,0) ∈ B τ := by
    by_contra ho
    exact ha l hl.2 ⟨hQD hl.1,hp i U τ (hU.enlarge (hy.trans inter_subset_left)) ht l hlt ho⟩
  have top := (hU.enlarge hy).prefix_top (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) hB ht.value cover
  exact ⟨cover,top,h.top_jump hm hu hk hb hg hc hF hi.1 hi.2
    (hU.enlarge inter_subset_left) ht top⟩

end InfinitaryCombinatorics.PCF

/-!
# Interleaving prefix maxima and ambient factors

Uniqueness at a cut lets one close below a single function.
The resulting separation is uniform in the witnessing ultrafilters
and surviving subtraces.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

def SeparatedDefects (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (R : Set (Point δ)) : Prop :=
  ∀ i U τ, CutLaw R i U → TerminalDefect k μ U τ → ∀ j ∈ R, i < j → τ < k j

theorem DominantTrace.separate (h : DominantTrace k μ B E R)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hR : IsClub R) :
    ∃ T ⊆ R, IsClub T ∧ DominantTrace k μ B E T ∧ SeparatedDefects k μ T := by
  classical
  have aux (i) : ∃ j, ∀ U τ, CutLaw R i U → TerminalDefect k μ U τ → τ < k j := by
    by_cases hy : ∃ U τ, CutLaw R i U ∧ TerminalDefect k μ U τ
    · obtain ⟨U,τ,hU,ht⟩ := hy
      obtain ⟨j,hj⟩ := he τ ht.below
      refine ⟨j,fun V ν hv hν => ?_⟩
      exact ((h i V ν hv hν).2.1.unique (h i U τ hU ht).2.1).trans_lt hj
    exact ⟨i,fun U τ hU ht => (hy ⟨U,τ,hU,ht⟩).elim⟩
  choose g hbound using aux
  obtain ⟨K,hK,hcl⟩ := club_closed_below hd hu g
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  refine ⟨R ∩ K,inter_subset_left,hR.inter hcf hK,
    fun i U τ hU => h i U τ (hU.enlarge inter_subset_left),?_⟩
  exact fun i U τ hU ht j hj hlt =>
    (hbound i U τ (hU.enlarge inter_subset_left) ht).trans (hg (hcl j hj.2 i hlt))

end InfinitaryCombinatorics.PCF

/-!
# Club-persistent omissions or interleaved prefix maxima

A necessary alternative for a failure of Gitik–Schindler–Shelah,
Sh:805 Theorem 2.7. Both conclusions concern the original terminal
row and genuine missing labels. Neither is ruled out here.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

theorem FiniteRowClub.omissions_or_tops (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))

    (hbad : ¬ OmegaOneClub k μ) (hA : IsClub A) :
    ∃ C ⊆ A, ∃ D B P r f, ReceiverData k μ C D B P r f ∧
      ((∃ d, PcfProject.Stationary {l | MarkedTrace k μ B D P r f d l}) ∨
        ∃ E ⊆ D, IsClub E ∧ ∃ R ⊆ E, IsClub R ∧ DominantTrace k μ B E R ∧
          SeparatedDefects k μ R ∧
          PcfProject.Stationary {i ∈ R | ∃ U τ, CutLaw R i U ∧ TerminalDefect k μ U τ ∧
            PrefixTop k E i τ ∧ omegaStep (omegaStep (k i)) < τ}) := by
  obtain ⟨F,hF,S,B',P',r',f',h⟩ := hf.receiver_data hm hd hu hk hb hg hc hw hA
  refine ⟨F,hF,S,B',P',r',f',h,?_⟩
  by_cases hs : PcfProject.Stationary {l ∈ S | PersistentOmission k μ B' S l}
  · exact Or.inl (h.marked hd hu hk hs)
  obtain ⟨W,hW,hwc,Q,hQ,hqc,hdm⟩ :=
    hf.dominant_of_nonstationary hm hd hu hk hb hg hc hw h.club h.system hs
  obtain ⟨Y,hY,hy,htop,hsep⟩ := hdm.separate hd hu hg he hqc
  obtain ⟨Z,hZ,_,_,hst⟩ := hf.stationary_terminal_cuts hm hd hu hk hb hg hc he hw hbad hy
  refine Or.inr ⟨W,hW,hwc,Y,hY.trans hQ,hy,htop,hsep,stationary_mono ?_ hst⟩
  rintro i ⟨hi,_,X,hX,_,_,τ,hlo,hn,_,_,U,hU,hτ,_⟩
  have hcut := hU.enlarge (hX.trans hZ)
  have hdef : TerminalDefect k μ U τ := ⟨hlo,hn,hτ⟩
  exact ⟨strictLimitPoints_subset_of_dirSupClosed hy.dirSupClosed
    (strictLimitPoints_mono hZ hi),U,τ,hcut,hdef,(htop i U τ hcut hdef).2⟩

end InfinitaryCombinatorics.PCF
