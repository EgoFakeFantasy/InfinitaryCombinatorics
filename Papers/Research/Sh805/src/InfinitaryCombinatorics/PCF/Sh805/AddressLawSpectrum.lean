import InfinitaryCombinatorics.PCF.Sh805.HeightLawFamily

/-!
# A fixed-height extension gives an actual reading in the corresponding finite band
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

theorem selectedRowLaw.fixed (h : K.Eventually (fun x => m x = n)) :
    K.fubini (selectedRowLaw m) =
      (K.fubini CutFiber.law).pushforward (fun j => (j,n+1)) :=
  fubini_ae_congr (W := selectedRowLaw m)
    (W' := fun x => x.law.pushforward (fun j => (j,n+1)))
    (K.eventually_mono h fun x hx => by unfold selectedRowLaw; rw [hx])

theorem ClubReservoir.fixed_band (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (hK : K.IsUltrafilterDual) (hl : (cutFiberIdeal P hd h.uncountable).Le K)
    (hm : K.Eventually (fun x => m x = n)) :
    ∃ r ≤ n, HasTrueCofinality (frame (rowArray k) (K.fubini (selectedRowLaw m)))
      (length (finStep μ (r+1))) := by
  have hu := hK.fubini CutFiber.law (fun x => (x.cut w.toClubPressure).ultra)
  have hh := fubini_above hl CutFiber.law
  rw [w.law hd h.uncountable] at hh
  obtain ⟨τ,_,ht⟩ := (h.reading (n+1)).realize hu
  have ht' : τ ∈ ReadingSet (horizontalRow k (n+1)) ((pointNS hd h.uncountable).localize (· ∈ E)) :=
    ⟨_,hu,hh,ht⟩
  obtain ⟨r,hr,rfl⟩ := (h.source_band hd hc ht').2
  refine ⟨r,hr,?_⟩
  rw [selectedRowLaw.fixed hm]
  exact (readout_tcf_iff (fun j => (j,n+1)) (rowArray_regular h.aleph)
    (fun t => (h.size t.1).trans (base_lt_horizontalRow k t.2 t.1)) hu _).mpr ht

end InfinitaryCombinatorics.PCF

/-!
# Read only the finite exponent whose value is truly attained on a fixed height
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

noncomputable section

def topHeight (μ : Cardinal.{u}) (r : ULift.{u} ℕ) := finStep μ (r.down+1)

end

def hitHeights (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (K : Ideal (CutFiber P))
    (m : CutFiber P → ℕ) : Set (ULift.{u} ℕ) :=
  {r | ∃ Q ∈ FixedHeightLaw K m, HasTrueCofinality
    (frame (rowArray k) (Q.fubini (selectedRowLaw m))) (length (topHeight μ r))}

theorem topHeight.injective (μ : Cardinal.{u}) : Function.Injective (topHeight μ) := by
  rintro ⟨r⟩ ⟨s⟩ h
  exact congrArg ULift.up (Nat.succ.inj ((finStep_strictMono μ).injective h))

theorem hitHeights.codes {g : (FixedHeightLaw K m) → ULift.{u} ℕ}
    (hg : ∀ Q, HasTrueCofinality
      (frame (rowArray k) (Q.val.fubini (selectedRowLaw m))) (length (topHeight μ (g Q)))) :
    range g = hitHeights k μ K m := by
  ext r
  constructor
  · rintro ⟨Q,rfl⟩
    exact ⟨_,Q.property,hg Q⟩
  rintro ⟨Q,hQ,ht⟩
  exact ⟨⟨Q,hQ⟩,topHeight.injective μ (unique_tcf _ (hg ⟨Q,hQ⟩) ht)⟩

end InfinitaryCombinatorics.PCF

/-!
# Exact spectrum of a mixed law via the finite heights hit over all slices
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

theorem ClubReservoir.mixed_range (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (m : CutFiber P → ℕ) (τ : Cardinal.{u}) :
    let K₀ := cutFiberIdeal P hd h.uncountable
    τ ∈ ReadingSet (rowArray k) (K₀.fubini (selectedRowLaw m)) ↔
      OnSupport (topHeight μ) (hitHeights k μ K₀ m) τ := by
  intro K₀
  let T := FixedHeightLaw K₀ m
  let W (Q : T) := Q.val.fubini (selectedRowLaw m)
  have hh (Q : T) := Q.property
  have hu (Q : T) : (W Q).IsUltrafilterDual :=
    (hh Q).1.fubini _ fun x => (x.cut w.toClubPressure).ultra.pushforward _
  have hc' (Q : T) : ∃ r : ULift.{u} ℕ,
      HasTrueCofinality (frame (rowArray k) (W Q)) (length (topHeight μ r)) := by
    obtain ⟨n,hn⟩ := (hh Q).2.2
    obtain ⟨r,_,ht⟩ := w.fixed_band h hd hc (hh Q).1 (hh Q).2.1 hn
    exact ⟨ULift.up r,ht⟩
  choose g hg using hc'
  have hi : #(ULift.{u} ℕ) = ℵ₀ := by simp only [mk_uLift,mk_nat,lift_aleph0]
  have hp (t : Point δ × ℕ) : δ < rowArray k t :=
    (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
  have hs : (Ideal.emptyOnly T).fubini W = K₀.fubini (selectedRowLaw m) :=
    congrArg (fun U => U.fubini (selectedRowLaw m))
      (cutFiberIdeal.by_height P hd h.uncountable m)
  have hr := uniform_image (τ := τ) (π := g) (W := W) (b := topHeight μ)
    (rowArray_regular h.aleph) (fun t => h.pair_small.trans_lt (hp t))
    (fun t => hi.trans_lt (h.uncountable.trans (hp t)))
    (fun r => finStep_regular h.singular.aleph0_le r.down)
    (fun r => hi.trans_lt (h.singular.aleph0_le.trans_lt (lt_finStep_succ μ r.down)))
    hu hg
  rw [hs,hitHeights.codes (m := m) (k := k) (μ := μ) hg] at hr
  exact hr

end InfinitaryCombinatorics.PCF

/-!
# Locate the possible escaped values without a top pseudopower hypothesis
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

theorem topHeight.nonprincipal {U : Ideal (ULift.{u} ℕ)} (h : U.IsUltrafilterDual)
    (hn : ∀ i, U ≠ Ideal.excludePoint i) (μ : Cardinal.{u}) :
    ∀ ξ < omegaStep μ, U.Eventually (fun i => ξ < topHeight μ i) := by
  intro ξ hξ
  obtain ⟨n,hl⟩ := below_omegaStep hξ
  let F : Finset (ULift.{u} ℕ) := (Finset.range n).image ULift.up
  refine U.eventually_mono (h.eventually_not_mem_finset_of_forall_ne_excludePoint hn F) ?_
  rintro ⟨r⟩ hr
  have hh : n ≤ r := le_of_not_gt fun h' => hr
    (Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr h',rfl⟩)
  exact hl.trans_le ((finStep_strictMono μ).monotone (Nat.succ_le_succ hh))

theorem topHeight.classify (hm : ℵ₀ ≤ μ) {T : Set (ULift.{u} ℕ)}
    (h : OnSupport (topHeight μ) T τ) :
    (∃ r ∈ T, topHeight μ r = τ) ∨
      (omegaStep μ < τ ∧ τ ≤ pseudopower (omegaStep μ) ∧
        TailWitness (topHeight μ) T (omegaStep μ) ℵ₀ τ) := by
  obtain ⟨U,hU,hn,ht⟩ := h
  have hr (r : ULift.{u} ℕ) : (topHeight μ r).IsRegular := finStep_regular hm r.down
  by_cases hs : ∃ i, U = Ideal.excludePoint i
  · obtain ⟨i,rfl⟩ := hs
    exact Or.inl ⟨i,not_not.mp hn,unique_tcf _ (principal_tcf _ hr i) ht⟩
  have hs₀ : ∀ i, U ≠ Ideal.excludePoint i := fun i hi => hs ⟨i,hi⟩
  have hW : TailWitness (topHeight μ) T (omegaStep μ) ℵ₀ τ :=
    ⟨true_length_regular hr hU.1 ht,U,hU.1,complete_aleph0 U,
      (hU.small_or_compl_small _).resolve_left hn,topHeight.nonprincipal hU hs₀ μ,ht⟩
  have ht' := omegaStep_singular hm
  have hs' : #T ≤ (omegaStep μ).ord.cof := by
    refine (mk_set_le T).trans ?_
    simp only [mk_uLift,mk_nat,lift_aleph0]
    exact (isRegular_cof (isSuccLimit_ord ht'.aleph0_le)).aleph0_le
  have hh := hW.representable ht' ht'.cof_ord_lt hr
    (fun r => finStep_lt_omegaStep μ (r.down+1)) hs'
  exact Or.inr ⟨hh.2.1,hh.le_pp.trans_eq (ppGammaStrict_cof ht'),hW⟩

end InfinitaryCombinatorics.PCF

/-!
# When the selected product itself has true cofinality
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

theorem ClubReservoir.fiber_proper (w : ClubReservoir E P)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) : (cutFiberIdeal P hd hu).IsProper := by
  have hp := w.proper hd hu
  rw [← cutFiberIdeal.site P hd hu] at hp
  exact fun hh => hp hh

theorem ClubReservoir.mixed_true (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (m : CutFiber P → ℕ) (τ : Cardinal.{u}) :
    let K₀ := cutFiberIdeal P hd h.uncountable
    HasTrueCofinality (frame (rowArray k) (K₀.fubini (selectedRowLaw m))) (length τ) ↔
      ∀ r ∈ hitHeights k μ K₀ m, topHeight μ r = τ := by
  intro K₀
  let U := K₀.fubini (selectedRowLaw m)
  have hw (x : CutFiber P) : (selectedRowLaw m x).IsUltrafilterDual :=
    (x.cut w.toClubPressure).ultra.pushforward _
  have hu : U.IsProper := fun hs =>
    (w.fiber_proper hd h.uncountable).not_eventually_of_forall_not
      (P := fun x => (selectedRowLaw m x).Small (fun _ => True)) (fun x => (hw x).1) hs
  have hp (t : Point δ × ℕ) : #(Point δ × ℕ) < rowArray k t :=
    h.pair_small.trans_lt ((h.large t.1).trans (base_lt_horizontalRow k t.2 t.1))
  rw [tcf_iff_on_extensions (rowArray_regular h.aleph) (U.eventually_of_forall hp) hu]
  constructor
  · rintro ht r ⟨Q,hQ,hr⟩
    exact unique_tcf _ hr (ht _ (hQ.1.fubini _ hw) (fubini_above hQ.2.1 _))
  intro hall V hV he
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (rowArray_regular h.aleph) hV
  have hs := (w.mixed_range h hd hc m ν).mp ⟨V,hV,he,ht⟩
  have hr (r : ULift.{u} ℕ) : (topHeight μ r).IsRegular := finStep_regular h.singular.aleph0_le _
  obtain ⟨r,hr',_⟩ := hs.lower hr
  rcases hs.point_or_erase hr r with hh | hh
  · exact (hh.2.symm.trans (hall r hr')) ▸ ht
  obtain ⟨s,hs',_⟩ := hh.lower hr
  exact (hs'.2 (topHeight.injective μ ((hall s hs'.1).trans (hall r hr').symm))).elim

end InfinitaryCombinatorics.PCF

/-!
# A reading above the first limit exists exactly for unbounded hit exponents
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

theorem topHeight.escape_iff (hm : ℵ₀ ≤ μ) (T : Set (ULift.{u} ℕ)) :
    (∃ τ, omegaStep μ < τ ∧ OnSupport (topHeight μ) T τ) ↔
      ∀ n : ℕ, ∃ r ∈ T, n ≤ r.down := by
  constructor
  · rintro ⟨τ,hτ,hr⟩ n
    rcases topHeight.classify hm hr with ⟨r,_,he⟩ | ⟨_,_,hw⟩
    · exact (hτ.not_ge (he.symm.trans_le (finStep_lt_omegaStep μ (r.down+1)).le)).elim
    obtain ⟨_,U,hU,_,he,hh,_⟩ := hw
    by_contra hn
    apply hU.not_eventually_of_forall_not _
      (U.eventually_and he (hh _ (finStep_lt_omegaStep μ n)))
    intro r h
    have hl : r.down < n := lt_of_not_ge (fun h' => hn ⟨r,h.1,h'⟩)
    exact h.2.not_ge ((finStep_strictMono μ).monotone hl)
  intro hh
  have hr (r : ULift.{u} ℕ) : (topHeight μ r).IsRegular :=
    finStep_regular hm _
  have hs (ξ) (hξ : ξ < omegaStep μ) :
      ∃ r ∈ T, ξ < topHeight μ r ∧ topHeight μ r < omegaStep μ := by
    obtain ⟨n,hn⟩ := below_omegaStep hξ
    obtain ⟨r,ht,hr⟩ := hh n
    exact ⟨r,ht,hn.trans_le ((finStep_strictMono μ).monotone
      (Nat.succ_le_succ hr)),finStep_lt_omegaStep _ _⟩
  obtain ⟨τ,hτ,_,ht⟩ := cofinal_support_pp (omegaStep_singular hm) hr hs
  exact ⟨τ,Order.succ_le_iff.mp hτ,ht⟩

end InfinitaryCombinatorics.PCF

/-!
# The address projection computes both the mixed spectrum and its true-value test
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

theorem AddressTable.source (q : AddressTable k μ D p) (hD : IsClub D)
    (w : ClubReservoir E P) (h : CutRowData k μ G C) (hd : δ.IsRegular) (n : ℕ) :
    ReadingSet (addressValue k μ)
      ((cutFiberIdeal P hd h.uncountable).pushforward fun x => p x n) =
      ReadingSet (horizontalRow k (n+1)) ((pointNS hd h.uncountable).localize (· ∈ E)) := by
  rw [← (q.fixed hD w.toClubPressure h hd n).spectrum,w.law hd h.uncountable]

theorem AddressTable.mixed (q : AddressTable k μ D p) (hD : IsClub D)
    (w : ClubReservoir E P) (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ i, ξ < k i) (m : CutFiber P → ℕ) (τ : Cardinal.{u}) :
    let K₀ := cutFiberIdeal P hd h.uncountable
    let L := K₀.pushforward fun x => p x (m x)
    (τ ∈ ReadingSet (addressValue k μ) L ↔ OnSupport (topHeight μ) (hitHeights k μ K₀ m) τ) ∧
    (HasTrueCofinality (frame (addressValue k μ) L) (length τ) ↔
      ∀ r ∈ hitHeights k μ K₀ m, topHeight μ r = τ) := by
  have hq := q.moving hD w.toClubPressure h hd m
  dsimp only
  exact ⟨by rw [← hq.spectrum]; exact w.mixed_range h hd hc m τ,
    (hq.proper_iff (w.fiber_proper hd h.uncountable)).symm.trans (w.mixed_true h hd hc m τ)⟩

theorem AddressTable.escape (q : AddressTable k μ D p) (hD : IsClub D)
    (w : ClubReservoir E P) (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ i, ξ < k i) (m : CutFiber P → ℕ) :
    let K₀ := cutFiberIdeal P hd h.uncountable
    let L := K₀.pushforward fun x => p x (m x)
    (∃ τ, omegaStep μ < τ ∧ τ ∈ ReadingSet (addressValue k μ) L) ↔
      ∀ n : ℕ, ∃ r ∈ hitHeights k μ K₀ m, n ≤ r.down := by
  dsimp only
  rw [← topHeight.escape_iff h.singular.aleph0_le]
  exact exists_congr fun τ => and_congr_right fun _ => (q.mixed hD w h hd hc m τ).1

end InfinitaryCombinatorics.PCF
