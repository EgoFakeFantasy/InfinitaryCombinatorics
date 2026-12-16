import InfinitaryCombinatorics.PCF.FiniteNormalCover
import InfinitaryCombinatorics.PCF.ScaleReflection
import InfinitaryCombinatorics.PCF.Sh805.CutWindows

/-!
# Normal height bounds at reflected cuts

We use a scale only over its specified proper ideal or a genuine larger ideal.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section CutBoundedTests

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem cofinal_bounded_test (hx : i ∈ StrictLimitPoints X) (hs : X ⊆ Iio i)
    (hcf : Order.cof (Iio i) ≠ ℵ₀) (g : Point δ → ℕ) :
    ∃ m, i ∈ StrictLimitPoints {j ∈ X | g j ≤ m} := by
  by_contra hn
  apply hcf
  apply cutWindow.cof (strict_cut_proper hx) hx (g := g)
  intro m
  by_contra hd
  apply hn
  refine ⟨m,hx.1,?_⟩
  intro t ht
  by_contra h
  exact hd ⟨t,ht,fun j hj ht' hl => h ⟨j,⟨hj,le_of_not_gt hl⟩,ht',hs hj⟩⟩

/-- Make a site-dependent threshold uniform on a cofinal
subfamily of the original sites. The subfamily is not asserted
to belong to the input ultrafilter. -/
theorem CutLaw.bound_fibre (h : CutLaw C i U) (hi : ∃ t, t < i)
    (hcf : Order.cof (Iio i) ≠ ℵ₀) {P : Point δ → ℕ → Prop}
    (he : U.Eventually fun j => ∃ d, ∀ n ≥ d, P j n) :
    ∃ X ⊆ C ∩ Iio i, i ∈ StrictLimitPoints X ∧ ∃ d, ∀ n ≥ d, ∀ j ∈ X, P j n := by
  classical
  let Z := {j ∈ C ∩ Iio i | ∃ d, ∀ n ≥ d, P j n}
  have hz : i ∈ StrictLimitPoints Z := h.accumulates hi (U.eventually_and h.sites he)
  have hsel (j : Point δ) : ∃ d, j ∈ Z → ∀ n ≥ d, P j n := by
    by_cases hm : j ∈ Z
    · exact ⟨hm.2.choose,fun _ => hm.2.choose_spec⟩
    exact ⟨0,fun hj => (hm hj).elim⟩
  choose g hg using hsel
  obtain ⟨m,hm⟩ := cofinal_bounded_test hz (fun _ hj => hj.1.2) hcf g
  exact ⟨{j ∈ Z | g j ≤ m},fun _ hj => hj.1.1,hm,m,
    fun n hn j hj => hg j hj.1 n (hj.2.trans hn)⟩

end CutBoundedTests

section PrefixCutProduct

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}

theorem prefix_cut_exists (hi : i ∈ StrictLimitPoints S) :
    ∃ W, CutLaw S i W := by
  have hl : i ∈ StrictLimitPoints (S ∩ Iio i) := by
    refine ⟨hi.1,fun l ht => ?_⟩
    obtain ⟨j,hj,h1,h2⟩ := hi.2 l ht
    exact ⟨j,⟨hj,h2⟩,h1,h2⟩
  obtain ⟨W,hW,hle⟩ := exists_ultrafilterDual_ideal_extending _ (strict_cut_proper hl)
  exact ⟨W,(cutWindow.law hW hle Subset.rfl).1⟩

end PrefixCutProduct

section PeakBandSandwich

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}

/-- All low generators are small on the original index domain.
The arbitrary selector may repeat the same actual coordinate. -/
theorem JechSystem.sandwich_readout {I A : Type u} {a : A → Cardinal.{u}}
    {K : Ideal I} {B : Cardinal.{u} → Set A} (h : JechSystem a B)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t)
    (hi : ∀ t, #I < a t) (hK : K.IsProper)
    (r : I → A) (ht : K.Eventually fun l => r l ∈ B τ)
    (hl : ∀ ν < τ, K.Eventually fun l => r l ∉ B ν) :
    HasTrueCofinality (frame (a ∘ r) K) (length τ) := by
  apply tcf_of_all_extensions (fun l => hr (r l)) (fun l => hi (r l)) hK
  intro V hV he
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := a ∘ r) (fun l => hr (r l)) hV
  have hz := hV.pushforward r
  have hc := (readout_tcf_iff r hr hi hV ν).mpr hv
  have hu : ν ≤ τ := h.tcf_le_of_mem hz hc
    ((Ideal.pushforward_eventually_iff _ _ _).mpr (he _ ht))
  have hg : τ ≤ ν := by
    by_contra! hf
    exact ultra_generator hr hp (h.generates ν) hz hc
      (V.subset_small (he _ (hl ν hf)) fun _ hm hn => hn hm)
  exact le_antisymm hu hg ▸ hv

end PeakBandSandwich

section PeakMeshReadout

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}

theorem PeakReadings.point_size (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (q : Point δ × ℕ) : #(Point δ) < rowArray k q :=
  (mk_le_of_injective (f := fun j : Point δ => (j,(0 : ℕ)))
    (fun _ _ he => congrArg Prod.fst he)).trans_lt (rowArray_progressive hk hp q)

end PeakMeshReadout

section GeneratorReadoutTest

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}

/-- No regularity premise needs to be added to the readout contract.
Use the minimality part of true cofinality, not just a scale witness. -/
theorem true_length_regular {a : I → Cardinal.{u}} (hr : ∀ i, (a i).IsRegular)
    (hK : K.IsProper) (h : HasTrueCofinality (frame a K) (length τ)) :
    τ.IsRegular := by
  obtain ⟨s⟩ := h.hasScaleWitness
  constructor
  · by_contra! hn
    have hl : ∀ i, #(Point τ) < a i := fun i => by
      simpa only [Point,mk_ord_toType] using hn.trans_le (hr i).aleph0_le
    let d : Point τ → Section a := s.seq
    obtain ⟨y,hy⟩ := section_bound hr hl d
    obtain ⟨j,hj⟩ := s.cofinal y
    exact hK.not_eventually_of_forall_not (P := fun i => y i ≤ d j i)
      (fun i => (hy j i).not_ge) hj
  obtain ⟨S,hS,hs⟩ := Order.exists_cof_eq (Point τ)
  have hc : (frame a K).IsCofinalFamily (fun i : S => s.seq i.val) := by
    intro y
    obtain ⟨x,hx⟩ := s.cofinal y
    obtain ⟨j,hj,hxj⟩ := hS x
    refine ⟨⟨j,hj⟩,?_⟩
    rcases hxj.eq_or_lt with h'|h'
    · exact h' ▸ hx
    exact (frame a K).eventuallyLe_trans hx (s.eventuallyLe_of_lt h')
  have hb := h.cardinal_le_of_cofinalFamily _ hc
  simpa only [length,Point,mk_ord_toType,hs,Ordinal.cof_toType] using hb

/-- A single family of named generators tests any readout on its
original index set. The low conditions are individual smallness,
not smallness of their union. -/
theorem JechSystem.readout_iff {A : Type u} {a : A → Cardinal.{u}}
    {B : Cardinal.{u} → Set A} (h : JechSystem a B)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t)
    (hi : ∀ t, #I < a t) (hK : K.IsProper) (r : I → A) :
    HasTrueCofinality (frame (a ∘ r) K) (length τ) ↔
      (K.Eventually fun l => r l ∈ B τ) ∧
      ∀ ν < τ, K.Eventually fun l => r l ∉ B ν := by
  refine ⟨?_,fun he => h.sandwich_readout hr hp hi hK r he.1 he.2⟩
  intro ht
  have hreg := true_length_regular (fun l => hr (r l)) hK ht
  refine ⟨((h.generates τ).comap r hr (fun l => hi (r l))).eventually_of_tcf
    (fun l => hr (r l)) (fun l => hi (r l)) hreg ht,?_⟩
  intro ν hv
  have hl := below_le_of_tcf (fun l => hr (r l)) hreg ht
  have hs := ((h.generates ν).comap r hr (fun l => hi (r l))).small
  exact K.subset_small (hl _ (below_mono _ (Order.succ_le_of_lt hv) _ hs))
    (fun _ hn => not_not.mp hn)

end GeneratorReadoutTest

section PeakReadoutLimits

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}

/-- Transfer along ideal extension, using the individual generator tests.
The larger ideal need not be ultra. -/
theorem JechSystem.readout_extend {A : Type u} {a : A → Cardinal.{u}}
    {B : Cardinal.{u} → Set A} (h : JechSystem a B)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t) (hi : ∀ t, #I < a t)
    (hK : K.IsProper) (hJ : J.IsProper) (hl : K.Le J) (r : I → A)
    (ht : HasTrueCofinality (frame (a ∘ r) K) (length τ)) :
    HasTrueCofinality (frame (a ∘ r) J) (length τ) := by
  obtain ⟨he,hv⟩ := (h.readout_iff hr hp hi hK r).mp ht
  exact (h.readout_iff hr hp hi hJ r).mpr ⟨hl _ he,fun ν hn => hl _ (hv ν hn)⟩

end PeakReadoutLimits

section NormalHeight

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}

/-- Relative heights preserved by true cofinality over normal ideals.
The ideal is arbitrary, not required to be saturated or prime. -/
structure NormalHeight (F : Cardinal.{u} → Cardinal.{u}) : Prop where
  grows : ∀ μ, μ ≤ F μ
  bound : ∀ {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}} {K : Ideal (Point δ)},
    δ.IsRegular → ℵ₀ < δ → δ < μ → μ.IsSingular →
    (∀ i, k i < μ) → ContinuousBelow k →
    (∀ i, (b i).IsRegular) → (∀ i, b i < μ) → K.IsProper → IsNormalIdeal K →
    (∀ ρ < μ, K.Eventually fun i => ρ < b i) →
    (K.Eventually fun i => b i ≤ F (k i)) →
    τ.IsRegular → HasTrueCofinality (frame b K) (length τ) → τ ≤ F μ

theorem NormalHeight.base : NormalHeight (fun x : Cardinal.{u} => x) := by
  refine ⟨fun _ => le_rfl,?_⟩
  intro δ μ τ k b K hd hu hl hm hk hc hr hb hj hn he hw ht h
  exact IsNormalIdeal.tcf_le_finStep (n := 0) hd hu hl hm hk hc hr hb hj hn he hw ht h

/-- If the proposed successor cap fails, represent the cap itself on
the very same ideal. The different true values force strict pointwise
disagreement almost everywhere, not just on a positive set. -/
theorem NormalHeight.succ (hF : NormalHeight F) :
    NormalHeight (fun x => Order.succ (F x)) := by
  refine ⟨fun x => (hF.grows x).trans (Order.le_succ _),?_⟩
  intro δ μ τ k b K hd hu hl hm hk hc hr hb hj hn he hw ht h
  by_contra! hlt
  have hreg := isRegular_succ (hm.aleph0_le.trans (hF.grows μ))
  have hs : #(Point δ) < μ := (mk_ord_toType _).trans_lt hl
  obtain ⟨a,ha,hle,htend,hval⟩ := OrdinalProduct.profile_of_directed hm hs hr hb hj he
    hreg ((hF.grows μ).trans_lt (Order.lt_succ _)) (directed_of_tcf hr ht h hlt.le)
  have hne := tcf_disagreement ha hr hreg ht hlt.ne hval h
  have hw' : K.Eventually fun i => a i ≤ F (k i) :=
    K.eventually_mono (K.eventually_and hw hne) fun i p =>
      Order.lt_succ_iff.mp (((hle i).lt_of_ne p.2).trans_le p.1)
  exact (Order.lt_succ _).not_ge (hF.bound hd hu hl hm hk hc ha
    (fun i => (hle i).trans_lt (hb i)) hj hn htend hw' hreg hval)

end NormalHeight

section NormalHeightLimit

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}

/-- A countable envelope can be tested on just one positive
localization. This does not assert any countable intersection property
for stationary sets. -/
theorem NormalHeight.sup {D : ℕ → Cardinal.{u} → Cardinal.{u}}
    (hD : ∀ n, NormalHeight (D n)) :
    NormalHeight (fun x => ⨆ n, D n x) := by
  refine ⟨fun x => ((hD 0).grows x).trans (le_ciSup Cardinal.bddAbove_of_small 0),?_⟩
  intro δ μ τ k b K hd hu hl hm hk hc hr hb hj hn he hw ht h
  let A (n : ULift.{u} ℕ) := {i | b i ≤ D n.down (k i)}
  have hx : ∃ n, (K.localize (· ∈ A n)).IsProper := by
    by_contra! hz
    have hs (n) : K.Small (· ∈ A n) := Classical.byContradiction fun h' =>
      hz n ((K.localize_isProper_iff _).mpr h')
    have hsmall := hn.complete hd hu
      (show #(ULift.{u} ℕ) < δ by simpa only [mk_uLift,mk_nat,lift_aleph0] using hu) A hs
    have hneg : K.Eventually fun i => ∀ n : ULift.{u} ℕ, D n.down (k i) < b i := by
      apply K.subset_small hsmall
      intro i hi
      obtain ⟨n,hn'⟩ := not_forall.mp hi
      exact mem_iUnion.mpr ⟨n,le_of_not_gt hn'⟩
    apply hj.not_eventually_false
    apply K.eventually_mono (K.eventually_and (K.eventually_and hw hneg) (he _ (hu.trans hl)))
    rintro i ⟨⟨hle,hx⟩,hi⟩
    have hlt : (⨆ n : ULift.{u} ℕ, D n.down (k i)) < b i :=
      iSup_lt_of_lt_cof_ord (by simpa only [mk_uLift,mk_nat,lift_aleph0,(hr i).cof_ord] using hi) hx
    apply hlt.not_ge
    refine hle.trans (ciSup_le' fun n => ?_)
    exact le_ciSup (f := fun n : ULift.{u} ℕ => D n.down (k i))
      Cardinal.bddAbove_of_small ⟨n⟩
  obtain ⟨n,hj'⟩ := hx
  obtain ⟨s⟩ := strict_scale_of_tcf hr h ht
  have ht' := tcf_of_scale b ht ((s.withLargerIdeal _ (K.le_localize (· ∈ A n))).toScale hj')
  have hw' : (K.localize (· ∈ A n)).Eventually fun i => b i ≤ D n.down (k i) :=
    K.subset_small K.empty_small fun _ hi => hi.1 hi.2
  exact ((hD n.down).bound hd hu hl hm hk hc hr hb hj' (hn.localize (A n))
    (fun ρ hρ => K.le_localize _ _ (he ρ hρ)) hw' ht ht').trans
      (le_ciSup Cardinal.bddAbove_of_small n.down)

end NormalHeightLimit

section NormalBlocks

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}

theorem NormalHeight.finite (hF : NormalHeight F) (n : ℕ) :
    NormalHeight (fun x => finStep (F x) n) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    simpa only [finStep_succ] using ih.succ

theorem NormalHeight.block (hF : NormalHeight F) :
    NormalHeight (fun x => omegaStep (F x)) :=
  NormalHeight.sup (D := fun n x => finStep (F x) n) hF.finite

end NormalBlocks

section StationaryHeight

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}

/-- Realize a low value on the given stationary trace. The original
profile can have arbitrary regular values away from this trace. -/
theorem NormalHeight.stationary (hF : NormalHeight F)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hl : δ < μ) (hm : μ.IsSingular)
    (hk : ∀ i, k i < μ) (hc : ContinuousBelow k)
    (he : ∀ ρ < μ, ∃ t, ∀ j ≥ t, ρ < k j)
    (hr : ∀ i, (b i).IsRegular) (hp : ∀ i, δ < b i)
    (hx : ∀ j ∈ S, k j < b j ∧ b j < μ ∧ b j ≤ F (k j))
    (hs : PcfProject.Stationary S) :
    ∃ U : Ideal (Point δ), U.IsUltrafilterDual ∧ U.Eventually (· ∈ S) ∧
      (pointNS hd hu).Le U ∧ ∃ ν, ν.IsRegular ∧ ν ≤ F μ ∧
        HasTrueCofinality (frame b U) (length ν) := by
  classical
  let d (j) := if j ∈ S then b j else Order.succ δ
  have eq (j) (hj : j ∈ S) : d j = b j := if_pos hj
  have hr' (j) : (d j).IsRegular := by
    unfold d
    split
    · exact hr _
    exact isRegular_succ hd.aleph0_le
  have hp' (j) : #(Point δ) < d j := by
    rw [mk_ord_toType]
    unfold d
    split
    · exact hp _
    exact Order.lt_succ _
  have hb' (j) : d j < μ := by
    unfold d
    split
    · exact (hx j ‹_›).2.1
    exact hm.isSuccLimit.succ_lt hl
  let K := (pointNS hd hu).localize (· ∈ S)
  have hj : K.IsProper := (Ideal.localize_isProper_iff _ _).mpr
    (fun h => (nonstationary_iff_not_stationary S).mp h hs)
  have hS : K.Eventually (· ∈ S) := (pointNS hd hu).subset_small
    (pointNS hd hu).empty_small fun _ h => h.1 h.2
  have ho := (pointNS hd hu).le_localize (· ∈ S)
  obtain ⟨ν,hν,_,⟨U,hU,hu',h⟩,B,_,hB,ht⟩ := least_cofinality_extension hr' hp' hj
  have hsu := hu' _ hS
  refine ⟨U,hU,hsu,Ideal.le_trans ho hu',ν,hν,?_,
    tcf_of_eventual_eq hr' hr hU.1 hν (U.eventually_mono hsu eq) h⟩
  refine hF.bound hd hu hl hm hk hc hr' hb' hB
    (((pointNS_normal hd hu).localize S).localize B) ?_ ?_ hν ht
  · intro ρ hρ
    obtain ⟨t,ht'⟩ := he ρ hρ
    have ht'' : (pointNS hd hu).Eventually fun j => t ≤ j :=
      (pointNS_normal hd hu).2 {j | ¬ t ≤ j} ⟨_,PcfProject.isClub_Ici t,fun _ hle hnot => hnot hle⟩
    apply K.le_localize (· ∈ B)
    apply K.eventually_mono (K.eventually_and hS (ho _ ht''))
    rintro j ⟨hj,hj'⟩
    exact ((ht' j hj').trans (hx j hj).1).trans_eq (eq j hj).symm
  exact K.le_localize (· ∈ B) _ (K.eventually_mono hS fun j hj =>
    (eq j hj).trans_le (hx j hj).2.2)

end StationaryHeight

section NormalInitialPath

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}

/-- Produce a continuous path to this exact point, not just some
point of the same cofinality. Smooth a fundamental sequence by taking
the least strict upper bound of each proper initial segment. -/
theorem normal_path_to_cut (he : κ = Order.cof (Iio i)) (hu : ℵ₀ < κ) :
    κ.IsRegular ∧ ∃ w : Point κ → Point δ, ContinuousCut w i := by
  classical
  have hκ : κ.IsRegular := by
    rw [he,← Ordinal.cof_type]
    apply isRegular_cof
    rw [← Ordinal.one_lt_cof_iff,Ordinal.cof_type,← he]
    exact one_lt_aleph0.trans hu
  letI := Cardinal.noMaxOrder hκ.aleph0_le
  obtain ⟨q,hq,hco⟩ := fundamental he
  let A (t : Point κ) := {z | ∀ s < t, (q s).val < z}
  have hmin (t) : ∃ z ∈ A t, ∀ y ∈ A t, z ≤ y := by
    obtain ⟨z,hz,hl⟩ := wellFounded_lt.has_min (A t)
      ⟨(q t).val,fun _ hs => hq hs⟩
    exact ⟨z,hz,fun y hy => le_of_not_gt (hl y hy)⟩
  choose w hw hm using hmin
  have hb (t) : w t ≤ (q t).val := hm t _ (fun _ hs => hq hs)
  refine ⟨hκ,w,⟨?_,?_⟩,fun t => (hb t).trans_lt (q t).property,?_⟩
  · exact fun s t h => (hb s).trans_lt (hw t s h)
  · intro t ht z hz
    apply hm
    intro r hr
    obtain ⟨s,_,_⟩ := ht.lt_iff_exists_lt.mp hr
    exact (hw s r ‹r < s›).trans_le (hz (mem_image_of_mem _ ‹s < t›))
  intro z hz
  obtain ⟨_,⟨s,rfl⟩,hle⟩ := hco ⟨z,hz⟩
  obtain ⟨t,ht⟩ := exists_gt s
  exact ⟨t,(show z ≤ (q s).val from hle).trans_lt (hw t s ht)⟩

end NormalInitialPath

section StationaryPath

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}

theorem ContinuousCut.reflected (hw : ContinuousCut w i)
    (hr : κ.IsRegular) (hs : ReflectsAt S i) :
    PcfProject.Stationary {t | w t ∈ S} := by
  letI := point_nonempty hr
  intro D hD
  obtain ⟨_,hx,t,ht,rfl⟩ := hs _
    (isClub_image_of_isNormal_of_isCofinal hw.into.1 hw.into.2 hD)
  exact ⟨t,hx,ht⟩

theorem ContinuousCut.pull_base (hw : ContinuousCut w i)
    (hg : StrictMono k) (hc : ContinuousBelow k) :
    ContinuousBelow (fun t => k (w t)) := by
  intro t ht
  have hlim : w t ∈ StrictLimitPoints (univ : Set (Point δ)) := by
    obtain ⟨s,hs⟩ := not_isMin_iff.mp ht.not_isMin
    refine ⟨⟨w s,hw.normal.strictMono hs⟩,?_⟩
    intro z hz
    by_contra! he
    apply hz.not_ge
    apply hw.normal.mem_lowerBounds_upperBounds_of_isSuccLimit ht
    rintro _ ⟨s,hs,rfl⟩
    exact le_of_not_gt fun h => (hw.normal.strictMono hs).not_ge (he _ (mem_univ _) h)
  intro ρ hρ
  obtain ⟨z,hz,hlt⟩ := hc _ (isSuccLimit_of_mem_strictLimitPoints_univ hlim) _ hρ
  by_contra! he
  apply hz.not_ge
  apply hw.normal.mem_lowerBounds_upperBounds_of_isSuccLimit ht
  rintro _ ⟨s,hs,rfl⟩
  exact le_of_not_gt fun h => hlt.not_ge ((hg h).le.trans (he s hs))

end StationaryPath

section NormalReflectedRow

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}

/-- Realize the upper bound by a tail law on the given set.
Only the part below the cut has to lie under the envelope. -/
theorem NormalHeight.at_reflection (hF : NormalHeight F) (hu : ℵ₀ < δ)
    (hp : ∀ j, #(Point δ) < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : ℵ₀ < Order.cof (Iio i)) (href : ReflectsAt S i)
    (hb : ∀ j, (b j).IsRegular ∧ #(Point δ) < b j)
    (hstep : ∀ j < i, k j < b j ∧ b j < k i ∧ b j ≤ F (k j)) :
    ∃ U, CutLaw S i U ∧ ∃ ν, ν ≤ F (k i) ∧
      HasTrueCofinality (frame b U) (length ν) := by
  have hk (j) : δ < k j := (mk_ord_toType _).symm.trans_lt (hp j)
  have hi' := one_lt_aleph0.trans hi
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) (initial_acc hi' (stationary_isCofinal href)))
  let κ := Order.cof (Iio i)
  have hlt : κ < #(Point δ) :=
    (Order.cof_le_cardinalMk _).trans_lt ((initial_small _).trans_eq (mk_ord_toType _).symm)
  obtain ⟨hr,w,hw⟩ := normal_path_to_cut (κ := κ) (i := i) rfl hi
  have he (ρ) (hρ : ρ < k i) : ∃ t, ∀ u ≥ t, ρ < k (w u) := by
    obtain ⟨j,hj,hj'⟩ := hc i hlim _ hρ
    obtain ⟨t,ht'⟩ := hw.cofinal _ hj
    exact ⟨t,fun u hu' => hj'.trans (hg (ht'.trans_le (hw.normal.strictMono.monotone hu')))⟩
  obtain ⟨W,hW,hwS,hle,ν,hν,hbν,hval⟩ := hF.stationary hr hi (hlt.trans (hp i))
    (hc.singular hg hlim hu (hk i)) (fun t => hg (hw.lt t)) (hw.pull_base hg hc)
    he (b := fun t => b (w t)) (fun t => (hb _).1) (fun t => hlt.trans (hb _).2)
    (fun t _ => hstep _ (hw.lt t))
    (hw.reflected hr href)
  refine ⟨W.pushforward w,⟨hW.pushforward w,?_,?_⟩,ν,hbν,?_⟩
  · exact W.eventually_mono hwS (fun t ht' => ⟨ht',hw.lt t⟩)
  · intro j hj
    obtain ⟨t,ht'⟩ := hw.cofinal j hj
    have hh : (pointNS hr hi).Eventually fun u => t ≤ u :=
      (pointNS_normal hr hi).2 {u | ¬ t ≤ u} ⟨_,PcfProject.isClub_Ici t,fun _ hle' hn => hn hle'⟩
    exact W.eventually_mono (hle _ hh)
      (fun _ h' => ht'.trans_le (hw.normal.strictMono.monotone h'))
  exact tcf_pushforward_of_small_fibres w (fun _ => rfl) (fun j => (hb j).1)
    (fun j => (mk_subtype_le (fun t => w t = j)).trans_lt
      ((mk_ord_toType _).trans_lt (hlt.trans (hb j).2))) hW.1 hν hval

end NormalReflectedRow

end InfinitaryCombinatorics.PCF
