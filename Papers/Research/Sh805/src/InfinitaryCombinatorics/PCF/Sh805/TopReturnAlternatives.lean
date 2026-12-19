import InfinitaryCombinatorics.PCF.Sh805.AddressLawSpectrum
import InfinitaryCombinatorics.PCF.Sh805.NarrowPanelTrace
import InfinitaryCombinatorics.PCF.Sh805.TerminalTotalLaw

/-!
# On any free sum the source graph bounds the true code from above
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

theorem slotValue.above (hm : μ.IsSingular) (hJ : FreeHeights J)
    (ht : HasTrueCofinality (frame (slotValue u₀) J) (length τ)) :
    omegaStep μ < τ := by
  have hr := slotValue.regular u₀ hm
  have hτ := true_length_regular hr hJ.ultra.1 ht
  refine lt_of_le_of_ne (le_of_not_gt ?_) (fun he =>
    (omegaStep_singular hm.aleph0_le).not_isRegular (he.symm ▸ hτ))
  intro hh
  obtain ⟨n,hn⟩ := below_omegaStep hh
  have hs : OnSupport (slotValue u₀) {s | n ≤ s.down} τ :=
    ⟨J,hJ.ultra,fun hj => (hJ.ultra.small_iff_not_eventually _).mp hj (hJ.tail n),ht⟩
  obtain ⟨s,hs,hl⟩ := hs.lower hr
  exact hl.not_gt (hn.trans_le ((finStep_strictMono μ).monotone
    (Nat.succ_le_succ (le_trans (show n ≤ s.down from hs) (u₀.grows _)))))

theorem SlotRealization.source_le (z₀ : SlotRealization u₀ hd hu f m W)
    (w : ClubReservoir E P) (J : Ideal (ULift.{u} ℕ)) :
    ((pointNS hd hu).localize (· ∈ E)).Le ((J.fubini W).fubini CutFiber.law) := by
  have hl := fubini_above (z₀.extension J) CutFiber.law
  rw [w.law hd hu] at hl
  exact hl

theorem SlotRealization.free (z₀ : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (q : TracePlateau k μ G E d)
    (p₀ : AboveGlobalOmega k μ E hd hu) (ha : d ≤ a)
    (hJ : FreeHeights J) :
    HasTrueCofinality (frame (slotValue u₀) J) (length (Order.succ (omegaStep μ))) := by
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (slotValue.regular u₀ h.singular) hJ.ultra
  have hb := z₀.plain_quotient h hc w J
  have hl := p₀.ceiling h hc q (hb.proper hJ.ultra.1) (z₀.source_le w J)
    (fun j => ha.trans (z₀.source j)) ((hb.proper_iff hJ.ultra.1).mpr ht)
  have he : ν = Order.succ (omegaStep μ) :=
    le_antisymm hl (Order.succ_le_iff.mpr (slotValue.above h.singular hJ ht))
  exact he ▸ ht

end InfinitaryCombinatorics.PCF

/-!
# One honest cofinite scale and the same value on all four products
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

theorem SlotRealization.cofinite (z₀ : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (q : TracePlateau k μ G E d)
    (p₀ : AboveGlobalOmega k μ E hd hu) (ha : d ≤ a)
    (hJ : J.IsProper) (hl : (heightFr univ).Le J) :
    HasTrueCofinality (frame (slotValue u₀) J) (length (Order.succ (omegaStep μ))) := by
  have hw : #(ULift.{u} ℕ) = ℵ₀ := by simp only [mk_uLift,mk_nat,lift_aleph0]
  refine (tcf_iff_on_extensions (slotValue.regular u₀ h.singular)
    (J.eventually_of_forall (fun s => hw.trans_lt
      (h.singular.aleph0_le.trans_lt (lt_finStep_succ _ _)))) hJ).mpr ?_
  intro L hL hm
  exact z₀.free h hc w q p₀ ha (freeHeights_of_extends (Z := univ) hL (fun _ h' => hm _ (hl _ h')))

theorem SlotRealization.simultaneous (z₀ : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (q : TracePlateau k μ G E d)
    (p₀ : AboveGlobalOmega k μ E hd hu) (ha : d ≤ a)
    (t : AddressTable k μ D p) (hD : IsClub D)
    (hJ : J.IsProper) (hl : (heightFr univ).Le J) :
    let K := J.fubini W
    let V := K.fubini CutFiber.law
    let L := K.pushforward (fun x => p x (m x))
    let θ := Order.succ (omegaStep μ)
    HasTrueCofinality (frame (horizontalRow k 0) V) (length θ) ∧
    HasTrueCofinality (frame (pairedRow k f) V) (length θ) ∧
    HasTrueCofinality (frame (addressValue k μ) L) (length θ) ∧
    HasTrueCofinality (frame (slotValue u₀) J) (length θ) := by
  have ht := z₀.cofinite h hc w q p₀ ha hJ hl
  have he := z₀.transport h hc w t hD hJ (Order.succ (omegaStep μ))
  exact ⟨p₀.total h hc q ((z₀.plain_quotient h hc w J).proper hJ) (z₀.source_le w J),
    he.1.mpr ht,he.2.mpr ht,ht⟩

end InfinitaryCombinatorics.PCF

/-!
# No scheduling choice can evade the successor ceiling on the residual trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

theorem AboveGlobalOmega.moving_ceiling (p₀ : AboveGlobalOmega k μ E hd hu)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (q : TracePlateau k μ G E d)
    (hK : K.IsUltrafilterDual) (hk : (cutFiberIdeal P hd hu).Le K)
    (ht : HasTrueCofinality (frame (rowArray k) (K.fubini (selectedRowLaw m))) (length τ)) :
    τ ≤ Order.succ (omegaStep μ) := by
  by_cases hh : ∃ n, K.Eventually (fun x => m x = n)
  · obtain ⟨n,hn⟩ := hh
    obtain ⟨r,_,hr⟩ := w.fixed_band h hd hc hK hk hn
    exact (unique_tcf _ ht hr).trans_le
      ((finStep_lt_omegaStep μ (r+1)).trans (Order.lt_succ _)).le
  have hm (r : ℕ) : K.Eventually (fun x => r ≤ m x) := by
    induction r with
    | zero => exact K.eventually_of_forall fun _ => Nat.zero_le _
    | succ r ih =>
      have hz : K.Small (fun x => m x = r) :=
        (hK.small_iff_not_eventually _).mpr fun hx => hh ⟨r,hx⟩
      exact K.subset_small (K.union_small ih hz) fun x hx => by
        by_cases hl : r ≤ m x
        · exact Or.inr (le_antisymm (Nat.le_of_not_gt hx) hl)
        exact Or.inl hl
  have he := fubini_above hk CutFiber.law
  rw [w.law hd hu] at he
  have hv := hK.fubini (selectedRowLaw m) fun x =>
    (x.cut w.toClubPressure).ultra.pushforward _
  apply h.system.tcf_le_of_mem hv ht
  have hg : K.Eventually (fun x => x.law.Eventually
      (fun j => (j,0) ∈ G (Order.succ (omegaStep μ)))) := he _ (p₀.terminal_hat h hc q)
  have hl : K.Eventually (fun x => x.law.Eventually (· ∈ E)) :=
    he _ ⟨_,IsClub.univ,fun _ _ hh => hh.1 hh.2⟩
  refine K.eventually_mono (K.eventually_and (hm d) (K.eventually_and hg hl)) ?_
  intro x hx
  exact x.law.eventually_mono (x.law.eventually_and hx.2.1 hx.2.2)
    fun j hj => h.system.transitive _ _ hj.1 (q.tail _ hj.2 _ hx.1)

theorem AboveGlobalOmega.address_ceiling (p₀ : AboveGlobalOmega k μ E hd hu)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (q : TracePlateau k μ G E d)
    (t : AddressTable k μ D p) (hD : IsClub D) (m : CutFiber P → ℕ)
    (ht : τ ∈ ReadingSet (addressValue k μ)
      ((cutFiberIdeal P hd hu).pushforward (fun x => p x (m x)))) :
    τ ≤ Order.succ (omegaStep μ) := by
  obtain ⟨L,hL,hk,ht⟩ := ht
  obtain ⟨Q,hQ,hsub,rfl⟩ := projection_lift hL hk
  exact p₀.moving_ceiling h hc w q hQ hsub
    (((t.moving hD w.toClubPressure h hd m).extend hsub).ultra_iff hQ |>.mpr ht)

end InfinitaryCombinatorics.PCF

/-!
# The full moving spectrum has at most one nonfinite return
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

theorem AboveGlobalOmega.exact_spectrum (p₀ : AboveGlobalOmega k μ E hd hu)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (q : TracePlateau k μ G E d)
    (t : AddressTable k μ D p) (hD : IsClub D) (m : CutFiber P → ℕ) (τ : Cardinal.{u}) :
    let K₀ := cutFiberIdeal P hd hu
    let A := hitHeights k μ K₀ m
    τ ∈ ReadingSet (addressValue k μ) (K₀.pushforward fun x => p x (m x)) ↔
      (∃ r ∈ A, topHeight μ r = τ) ∨
      (τ = Order.succ (omegaStep μ) ∧ ∀ n : ℕ, ∃ r ∈ A, n ≤ r.down) := by
  dsimp only
  constructor
  · intro ht
    rcases topHeight.classify h.singular.aleph0_le
        ((t.mixed hD w h hd hc m τ).1.mp ht) with hh|⟨hh,_⟩
    · exact Or.inl hh
    exact Or.inr ⟨le_antisymm (p₀.address_ceiling h hc w q t hD m ht)
      (Order.succ_le_iff.mpr hh),(t.escape hD w h hd hc m).mp ⟨τ,hh,ht⟩⟩
  rintro (⟨r,hr,rfl⟩|⟨rfl,hr⟩)
  · exact (t.mixed hD w h hd hc m _).1.mpr
      ⟨_,Ideal.excludePoint_isUltrafilterDual r,fun h' => h' hr,
        principal_tcf (topHeight μ) (fun z => finStep_regular h.singular.aleph0_le z.down) r⟩
  obtain ⟨ν,hν,hv⟩ := (t.escape hD w h hd hc m).mpr hr
  have he := le_antisymm (p₀.address_ceiling h hc w q t hD m hv)
    (Order.succ_le_iff.mpr hν)
  exact he ▸ hv

end InfinitaryCombinatorics.PCF

/-!
# Finite terminal return or exact cofinite escape on an original reservoir
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

/-- This is a necessary alternative at the global top, not a solution of
the below-μ part of Sh:805, Theorem 2.7. The proper-law, same-projection
version on the escaping side is `SlotRealization.simultaneous`. -/
theorem FiniteRowClub.top_return_alternatives (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    ∃ C E G d a, (∀ j ∈ E, Order.cof (Iio j) = ℵ₀) ∧
      CutRowData k μ G C ∧ TracePlateau k μ G E d ∧ d ≤ a ∧
      ClubReservoir E (HighContact k E a) ∧
      ((∃ T ⊆ E, ∃ r b, TerminalPlateau G μ T r b) ∨
        (AboveGlobalOmega k μ E hd hu ∧
          HasTrueCofinality (frame (horizontalRow k 0) ((pointNS hd hu).localize (· ∈ E)))
            (length (Order.succ (omegaStep μ))) ∧
          ∃ u₀ : SlotMenu G μ E a, ∃ f m, ∃ W : ULift.{u} ℕ → Ideal (CutFiber (HighContact k E a)),
            SlotRealization u₀ hd hu f m W ∧
            HasTrueCofinality (frame (slotValue u₀) (heightFr univ))
              (length (Order.succ (omegaStep μ))))) := by
  let S := {j : Point δ | Order.cof (Iio j) = ℵ₀}
  have hs : PcfProject.Stationary S := by
    intro D hD
    obtain ⟨t,ht,hl⟩ := club_cof_point isRegular_aleph0 hd hu hD
    exact ⟨t,ht,strictLimitPoints_subset_of_dirSupClosed hD.dirSupClosed hl⟩
  obtain ⟨C,E,G,d,a,hE,h,q,ha,w⟩ := hf.reservoir hm hd hu hk hb hg hc he hw hbad hs
  refine ⟨C,E,G,d,a,fun _ hj => hE hj,h,q,ha,w,?_⟩
  rcases h.top_alternatives hd he E with hl|hl
  · exact Or.inl hl
  obtain ⟨z⟩ := hl.menu h he q.stationary (fun _ hj => hE hj) a
  obtain ⟨f,m,W,hw⟩ := z.realize w hd hu
  exact Or.inr ⟨hl,hl.total h he q (global_trace_proper hd hu q.stationary)
    (fun _ hs => hs),z,f,m,W,hw,hw.cofinite h he w q hl ha
      (heightFr_proper (fun n => ⟨n,mem_univ _,le_rfl⟩)) (fun _ hs => hs)⟩

end InfinitaryCombinatorics.PCF
