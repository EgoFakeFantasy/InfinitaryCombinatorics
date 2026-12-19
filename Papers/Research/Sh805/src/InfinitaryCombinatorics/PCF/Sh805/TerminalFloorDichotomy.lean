import InfinitaryCombinatorics.PCF.Sh805.GuardedTerminalLift

/-!
# One finite low cover for all late row addresses attainable on a fixed floor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
def addressSlab (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (d : ℕ) : Set (Point δ × ℕ) :=
  {x | ∃ n ≥ d, ∃ s, x = (s,n+1) ∧ TailAddress k (terminalFloor k B R d) i n s}

theorem FloorCover.controls_slab (h : FloorCover k B (terminalFloor k B R d) i τ A)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) :
    ∀ x ∈ addressSlab k B R i d, ∃ t ∈ A, x ∈ B (horizontalRow k 0 t) := by
  rintro _ ⟨n,hn,s,rfl,V,hV,hv⟩
  obtain ⟨t,ht,he⟩ := h.covers V hV
  have ha : V.Eventually fun j => (j,n+1) ∈ B (horizontalRow k 0 t) :=
    V.eventually_mono (V.eventually_and hV.sites he)
      fun j hj => hB.transitive _ (j,0) hj.2 (hj.1.1.2 n hn)
  have hz := hV.ultra.pushforward (fun j => (j,n+1))
  refine ⟨t,ht,?_⟩
  apply ((hB.closed _).subset : pcfClosure (rowArray k) (B _) ⊆ _)
  exact ⟨_,hz,fun hh => (hz.small_iff_not_eventually _).mp hh ha,
    (raw_height_iff hk hp hV.ultra (fun _ => n) _).mpr hv⟩

theorem FloorCover.bounds_slab (h : FloorCover k B (terminalFloor k B R d) i τ A)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (hv : OnSupport (rowArray k) (addressSlab k B R i d) ν) :
    ∃ t ∈ A, ν ≤ horizontalRow k 0 t ∧ horizontalRow k 0 t < τ := by
  classical
  obtain ⟨H,hH,hx,ht⟩ := hv
  have he : H.Eventually (· ∈ (addressSlab k B R i d)) :=
    not_not.mp (fun hh => hx ((hH.small_iff_not_eventually _).mpr hh))
  obtain ⟨s,hs,hh⟩ := hH.exists_eventually_of_finset_cover
    (P := fun t x => x ∈ B (horizontalRow k 0 t)) h.finite.toFinset
    (H.eventually_mono he fun x hx => by
      obtain ⟨t,ht,hm⟩ := h.controls_slab hk hp hB x hx
      exact ⟨t,h.finite.mem_toFinset.mpr ht,hm⟩)
  have hs' := h.finite.mem_toFinset.mp hs
  exact ⟨s,hs',hB.tcf_le_of_mem hH ht hh,(h.label _ hs').1⟩

end InfinitaryCombinatorics.PCF

/-!
# No alternative address witnesses on bounded floors for maximal tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
def AllSlabsLow (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) : Prop :=
  ∀ d, ∃ A, FloorCover k B (terminalFloor k B R d) i τ A ∧
    (∀ x ∈ addressSlab k B R i d, ∃ t ∈ A, x ∈ B (horizontalRow k 0 t)) ∧
    ∀ ν, OnSupport (rowArray k) (addressSlab k B R i d) ν →
      ∃ t ∈ A, ν ≤ horizontalRow k 0 t ∧ horizontalRow k 0 t < τ

theorem DominantTrace.low_slabs (h : DominantTrace k μ B E R)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hr : R ⊆ E) (hU : CutLaw R i U)
    (ht : TerminalDefect k μ U τ) (hn : ¬ OnOneFloor k B R i τ) :
    AllSlabsLow k B R i τ := by
  obtain ⟨F,hF⟩ := h.floors hk hp hB hU.strict_limit.1 hr (h _ _ _ hU ht).2.1 ht.below hn
  exact fun d => ⟨F d,hF d,(hF d).controls_slab hk hp hB,fun _ => (hF d).bounds_slab hk hp hB⟩

theorem AllSlabsLow.avoid (h : AllSlabsLow k B R i τ)
    (hu : H.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (rowArray k) H) (length τ)) (d : ℕ) :
    H.Eventually fun x => x ∉ addressSlab k B R i d := by
  apply (hu.eventually_or_eventually_not (· ∈ (addressSlab k B R i d))).resolve_left
  intro hm
  obtain ⟨_,_,_,ha⟩ := h d
  obtain ⟨_,_,hle,hlt⟩ := ha τ ⟨H,hu,fun hx =>
    (hu.small_iff_not_eventually _).mp hx hm,ht⟩
  exact hlt.not_ge hle

end InfinitaryCombinatorics.PCF

/-!
# Simultaneous deletion of all alternative bounded-floor addresses
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
theorem AllSlabsLow.delete (h : AllSlabsLow k B R i τ)
    (ht : OnSupport (rowArray k) L' τ) (d : ℕ) :
    OnSupport (rowArray k) (L' \ addressSlab k B R i d) τ := by
  obtain ⟨H,hu,hs,hv⟩ := ht
  have he : H.Eventually (· ∈ L') :=
    not_not.mp fun hh => hs ((hu.small_iff_not_eventually _).mpr hh)
  exact ⟨H,hu,fun hh => (hu.small_iff_not_eventually _).mp hh
    (H.eventually_and he (h.avoid hu hv d)),hv⟩

theorem AllSlabsLow.late (h : AllSlabsLow k B R i τ)
    (hp : FiniteRowPacket k (R ∩ Iio i) τ G) (d : ℕ) :
    ∃ a, ∀ n ≥ a, ∃ s ∈ G n, ¬ TailAddress k (terminalFloor k B R d) i n s := by
  by_contra! hn
  let L := {n | d ≤ n ∧ ∀ s ∈ G n, TailAddress k (terminalFloor k B R d) i n s}
  have hL : IsCofinal L := by
    intro a
    obtain ⟨n,hn',he⟩ := hn (max a d)
    exact ⟨n,⟨(max_le_iff.mp hn').2,he⟩,(max_le_iff.mp hn').1⟩
  obtain ⟨_,_,_,ha⟩ := h d
  obtain ⟨_,_,hle,hlt⟩ := ha τ ((hp.2.2.2 L hL).mono (by
    intro x hx
    obtain ⟨n,hn',s,hs,rfl⟩ := mem_iUnion₂.mp hx
    exact ⟨n,hn'.1,s,rfl,hn'.2 s hs⟩))
  exact hlt.not_ge hle

end InfinitaryCombinatorics.PCF

/-!
# A club-level alternative before choosing any defect law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
def PersistentFloor (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ)) (d : ℕ) : Prop :=
  ∀ Y ⊆ R, IsClub Y → ∃ i U τ, CutLaw (terminalFloor k B Y d) i U ∧ TerminalDefect k μ U τ

def EscapingFloors (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ)) : Prop :=
  ∀ i U τ, CutLaw R i U → TerminalDefect k μ U τ → ¬ OnOneFloor k B R i τ

theorem persistentFloor_or_escape (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hR : IsClub R) (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) :
    (∃ d, PersistentFloor k μ B R d) ∨ ∃ T ⊆ R, IsClub T ∧ EscapingFloors k μ B T := by
  classical
  by_cases hh : ∃ d, PersistentFloor k μ B R d
  · exact Or.inl hh
  have aux (d) : ∃ Y ⊆ R, IsClub Y ∧ ¬ ∃ i U τ, CutLaw (terminalFloor k B Y d) i U ∧
      TerminalDefect k μ U τ := by
    by_contra! hn
    exact hh ⟨d,hn⟩
  choose Y _ hY ha using aux
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  refine Or.inr ⟨R ∩ ⋂ d, Y d,inter_subset_left,hR.inter hcf (IsClub.iInter hcf hω hY),?_⟩
  rintro i U τ _ ht ⟨d,V,hV,hv⟩
  exact ha d ⟨i,V,τ,hV.enlarge fun _ hx => ⟨mem_iInter.mp hx.1.2 d,hx.2⟩,
    ht.below,ht.missing,hv⟩

theorem PersistentFloor.stationary (h : PersistentFloor k μ B R d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hT : T ⊆ R) (ht : IsClub T) :
    PcfProject.Stationary (terminalFloor k B T d) := by
  by_contra hn
  obtain ⟨A,hA,ha⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨i,U,τ,hU,_⟩ := h (T ∩ A) (inter_subset_left.trans hT) (ht.inter hcf hA)
  exact hU.ultra.1.not_eventually_false
    (U.eventually_mono hU.sites fun t hx => ha t hx.1.1.2 ⟨hx.1.1.1,hx.1.2⟩)

end InfinitaryCombinatorics.PCF

/-!
# Reflecting at a defect carried by exactly the persistent floor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
theorem PersistentFloor.reflected (h : PersistentFloor k μ B R d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hB : JechSystem (rowArray k) B) (hT : T ⊆ R)
    (ht : IsClub T) (hx : TracePlateau k μ B (terminalFloor k B T d) d) :
    ∃ i ∈ T, ∃ U τ, CutLaw (terminalFloor k B T d) i U ∧ TerminalDefect k μ U τ ∧
      ∃ Y, i ∈ Y ∧ CutLaw Y i U ∧ TerraceReflection k μ B (terminalFloor k B T d) Y := by
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨A,hA,ha⟩ := row_anchor_club hd hu hk hB hx.stationary hx.rows
  have hta := ht.inter hcf hA
  obtain ⟨i,U,τ,hU,hv⟩ := h (T ∩ A) (inter_subset_left.trans hT) hta
  have hi := strictLimitPoints_subset_of_dirSupClosed hta.dirSupClosed
    (hU.enlarge (E := T ∩ A) (fun _ hy => hy.1)).strict_limit
  let Y := insert i (terminalFloor k B (T ∩ A) d ∩ Iio i)
  have hy : CutLaw Y i U :=
    ⟨hU.ultra,U.eventually_mono hU.sites fun _ hz => ⟨Or.inr hz,hz.2⟩,hU.finalSeg⟩
  have hY (t) (ht' : t ∈ Y) : t ∈ A ∧ t ≤ i := by
    rcases ht' with (rfl | hn)
    · exact ⟨hi.2,le_rfl⟩
    exact ⟨hn.1.1.2,le_of_lt hn.2⟩
  refine ⟨i,hi.1,U,τ,hU.enlarge (fun _ hz => ⟨hz.1.1,hz.2⟩),hv,Y,Or.inl rfl,hy,?_⟩
  intro t ht' j hj hjt
  have hj' : j ∈ terminalFloor k B (T ∩ A) d ∩ Iio i :=
    (show j = i ∨ _ from hj).resolve_left (hjt.trans_le (hY _ ht').2).ne
  exact ⟨_,Subset.rfl,d,hx,ha t (hY _ ht').1 j
    ⟨⟨hj'.1.1.1,hj'.1.2⟩,hj'.1.1.2⟩ hjt⟩

end InfinitaryCombinatorics.PCF

/-!
# Persistent bounded floors give a guarded edge inside that very floor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
theorem PersistentFloor.edge (h : PersistentFloor k μ B R d)
    (hrec : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D)
    (hT : T ⊆ R) (ht : IsClub T) :
    ∃ i ∈ T, ∃ U τ, CutLaw (terminalFloor k B T d) i U ∧ TerminalDefect k μ U τ ∧
      ∃ G l Z, GuardedEdge k B (terminalFloor k B T d) i τ id G l Z := by
  let A := terminalFloor k B T d
  have hAR : A ⊆ R := fun _ hx => hT hx.1
  have hAE := hAR.trans hRE
  have hAD := hAE.trans hED
  have hx : TracePlateau k μ B A d := ⟨h.stationary hd hu hT ht,
    fun j hj => hc.singular hg (hrec.limits _ (hAD hj)) hu (hk j),
    fun n ν hν ho => hrec.rows n ν hν (ho.mono (hAD.trans hrec.sub)),fun _ hj => hj.2⟩
  obtain ⟨i,hi,U,τ,hU,hv,Y,hY,hY',ha⟩ := h.reflected hd hu hk hrec.system hT ht hx
  have hdom := hdm _ _ _ (hU.enlarge hAR) hv
  have htop := hdom.2.1
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hlim := hrec.limits i (hED (hRE (hT hi)))
  obtain ⟨G,hG⟩ := GuardedLabels.exists_cover h0 hp hrec.system hv.below hU.strict_limit.1 hx.rows id
  have hf := hG.support h0 hp hw hrec.system FloorSchedule.diagonal
    (fun t ht' => hdom.1 t (hAE ht')) ha hY hY' hv
  obtain ⟨l,Z,hr⟩ := hG.receiver h0 hp hg hc he hlim (hc.singular hg hlim hu (hk i)) hw hv hf
  refine ⟨i,hi,U,τ,hU,hv,G,l,Z,hG,hf,hr,hG.readout hU,fun W hW => ?_⟩
  choose c _ hc' using fun x => ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular h0 (t,0)) (hW.law x).ultra
  exact ⟨c,fun x => ⟨hc' x,hdm.on_cut hRE htop hv.below ⟨W x,(hW.law x).enlarge hAR,hc' x⟩⟩,
    fun H hu' hs hv' => ⟨hW.join hu',
      hW.margin h0 hp hrec.system FloorSchedule.diagonal hAE htop hu' hs hv',
      hW.profile h0 hp hrec.system FloorSchedule.diagonal hAE htop hc' hu' hs hv'⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# A single numerical threshold separates every fixed high row from the diagonal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
theorem fixed_rows_strict (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (ht : τ < μ)
    (hdom : ∀ t ∈ T, t < i → (t,0) ∈ B τ)
    (hr : ∀ n : ℕ, ∀ ν < μ, OnSupport (fun j => finStep (k j) (n+1)) T ν →
      ν ∈ range (fun j => finStep (k j) (n+1))) (d : ℕ) :
    ∃ a ≥ d, ∀ n ≥ a, ∀ V, CutLaw (terminalFloor k B T d) i V →
      ∃ s, finStep (k s) (n+1) < τ ∧ HasTrueCofinality
        (frame (pairedRow k (fun _ => n)) V) (length (finStep (k s) (n+1))) := by
  obtain ⟨m,hm⟩ := bounded_finStep_height τ
  refine ⟨max m d,le_max_right _ _,fun n hn V hV => ?_⟩
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun j => rowArray_regular hk (j,n+1)) hV.ultra
  have he : V.Eventually fun t => (t,n+1) ∈ B τ :=
    V.eventually_mono hV.sites fun t hx =>
      hB.transitive _ (t,0) (hdom t hx.1.1 hx.2) (hx.1.2 n (max_le_iff.mp hn).2)
  have hle := pairedRow_le_of_generator hk hp hB hV.ultra hν he
  have ha : AtTail (pairedRow k (fun _ => n)) T i ν :=
    ⟨V,hV.enlarge (fun _ hx => hx.1),hν⟩
  obtain ⟨s,hs⟩ := hr n ν (hle.trans_lt ht) ha.onSupport
  refine ⟨s,lt_of_le_of_ne (hs.le.trans hle) (hm n (max_le_iff.mp hn).1 _),?_⟩
  change finStep (k s) (n+1) = ν at hs
  rw [hs]
  exact hν

end InfinitaryCombinatorics.PCF

/-!
# The same outer test reads each fixed cross-section below the diagonal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
def StrictSections (k : Point δ → Cardinal.{u}) (W : Point δ × ℕ → Ideal (Point δ))
    (τ : Cardinal.{u}) (a : ℕ) : Prop :=
  ∀ n ≥ a, ∃ g : Point δ × ℕ → Point δ,
    (∀ x, finStep (k (g x)) (n+1) < τ ∧ HasTrueCofinality
      (frame (pairedRow k (fun _ => n)) (W x)) (length (finStep (k (g x)) (n+1)))) ∧
    ∀ H : Ideal (Point δ × ℕ), H.IsUltrafilterDual → ∃ s, finStep (k s) (n+1) < τ ∧
      HasTrueCofinality (frame (fun x => finStep (k (g x)) (n+1)) H)
        (length (finStep (k s) (n+1))) ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) (H.fubini W))
        (length (finStep (k s) (n+1)))

theorem GuardedReadout.strict_sections
    (h : GuardedReadout k B (terminalFloor k B T d) i q G W)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (ha : ∀ n ≥ N, ∀ V, CutLaw (terminalFloor k B T d) i V →
      ∃ s, finStep (k s) (n+1) < τ ∧ HasTrueCofinality
        (frame (pairedRow k (fun _ => n)) V) (length (finStep (k s) (n+1)))) :
    StrictSections k W τ N := by
  intro n hn
  choose g hlo hg using fun x => ha n hn (W x) (h.law x)
  refine ⟨g,fun x => ⟨hlo x,hg x⟩,fun H hu => ?_⟩
  obtain ⟨s,hs,hv⟩ := ha n hn _ (h.join hu)
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed (a := fun x => finStep (k (g x)) (n+1))
    (fun x => finStep_regular (hk (g x)) n) hu
  have hf := fubini_tcf (a := pairedRow k (fun _ => n))
    (fun j => rowArray_regular hk (j,n+1)) (fun j => rowArray_progressive hk hp (j,n+1))
    W (fun x => (h.law x).ultra) hg hu hν
  exact ⟨s,hs,unique_tcf _ hf hv ▸ hν,hv⟩

end InfinitaryCombinatorics.PCF

/-!
# In every subclub a single floor carries the full mixed value, but no late cross-section does
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
theorem GuardedEdge.slab (h : GuardedEdge k B (terminalFloor k B T d) i τ q G l Z) :
    OnSupport (rowArray k) (addressSlab k B T i d) τ := by
  have hc : IsCofinal (Ici d : Set ℕ) :=
    fun n => ⟨max d n,mem_Ici.mpr (le_max_left d n),le_max_right d n⟩
  apply (h.packet.2.2.2 _ hc).mono
  intro x hx
  obtain ⟨n,hn,s,hs,rfl⟩ := mem_iUnion₂.mp hx
  exact ⟨n,hn,s,rfl,AtTail.mono (h.labels.labels n s hs).2.2 (fun _ hz => hz.1)⟩

def FixedFloorEdge (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ)) (d : ℕ) : Prop :=
  ∀ T ⊆ R, IsClub T → ∃ i ∈ T, ∃ U τ,
    CutLaw (terminalFloor k B T d) i U ∧ TerminalDefect k μ U τ ∧
    OnSupport (rowArray k) (addressSlab k B T i d) τ ∧
    ∃ G l Z, GuardedEdge k B (terminalFloor k B T d) i τ id G l Z ∧
      ∃ a ≥ d, ∀ W, GuardedReadout k B (terminalFloor k B T d) i id G W →
        StrictSections k W τ a

theorem PersistentFloor.fixed (h : PersistentFloor k μ B R d)
    (hrec : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) :
    FixedFloorEdge k μ B R d := by
  intro T hT ht
  obtain ⟨i,hi,U,τ,hU,hv,G,l,Z,hg'⟩ :=
    h.edge hrec hd hu hk hc hg he hw hdm hRE hED hT ht
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hdom := hdm _ _ _ (hU.enlarge (fun _ hz => hT hz.1)) hv
  obtain ⟨a,hle,ha⟩ := fixed_rows_strict h0 hp hrec.system hv.below (T := T)
    (fun t hy => hdom.1 t (hRE (hT hy)))
    (fun n ν hν ho => hrec.rows n ν hν (ho.mono (hT.trans (hRE.trans (hED.trans hrec.sub))))) d
  exact ⟨i,hi,U,τ,hU,hv,hg'.slab,G,l,Z,hg',a,hle,fun W hW => hW.strict_sections h0 hp ha⟩

end InfinitaryCombinatorics.PCF

/-!
# Persistent fixed-floor slabs or unavoidable escape on all bounded floors
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
def EscapingEdges (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ)) : Prop :=
  ∃ T ⊆ R, IsClub T ∧ EscapingFloors k μ B T ∧
    ∃ Y ⊆ T, IsClub Y ∧ ∀ i ∈ Y, ∀ U τ, CutLaw Y i U → TerminalDefect k μ U τ →
      AllSlabsLow k B T i τ ∧ ∀ q, FloorSchedule q → ∃ G l Z,
        GuardedEdge k B T i τ q G l Z ∧
        ∀ d, ∃ a, ∀ n ≥ a, ∃ s ∈ G n, ¬ TailAddress k (terminalFloor k B T d) i n s

theorem ReceiverData.floor_dichotomy (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) :
    (∃ d, FixedFloorEdge k μ B R d) ∨ EscapingEdges k μ B R := by
  rcases persistentFloor_or_escape hd hu hR k μ B with ⟨d,hp⟩ | ⟨T,hT,ht,hn⟩
  · exact Or.inl ⟨d,hp.fixed h hd hu hk hc hg he hw hdm hRE hED⟩
  have hdm' : DominantTrace k μ B E T :=
    fun i U τ hU hv => hdm i U τ (hU.enlarge hT) hv
  obtain ⟨Y,hY,hy,ha⟩ := h.guarded_edges hd hu hk hc hg he hw hdm' (hT.trans hRE) hED ht
  refine Or.inr ⟨T,hT,ht,hn,Y,hY,hy,fun i hi U τ hU hv => ?_⟩
  have hl := hdm'.low_slabs (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) h.system (hT.trans hRE)
    (hU.enlarge hY) hv (hn i U τ (hU.enlarge hY) hv)
  refine ⟨hl,fun q hq => ?_⟩
  obtain ⟨G,l,Z,hE⟩ := ha i hi U τ hU hv q hq
  exact ⟨G,l,Z,hE,hl.late hE.packet⟩

end InfinitaryCombinatorics.PCF
