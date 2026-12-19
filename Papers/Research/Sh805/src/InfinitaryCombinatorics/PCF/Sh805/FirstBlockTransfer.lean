import InfinitaryCombinatorics.PCF.Sh805.FirstGapRigidity

/-!
# A single Fréchet restriction reading the entire positive axis
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}

/-- Keep the terminal and all previously secured late values. In
addition, decide all earlier positive rows on the *same* restriction. -/
theorem FirstGapLadder.screen (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hi : Order.cof (Iio i) = ℵ₀) :
    ∃ f b, StationRowLadder k (range e) i (fun _ _ => True) (fun n _ => n+1) f b ∧
      ((Ideal.finiteSet ℕ).pushforward e).Le ((Ideal.finiteSet ℕ).pushforward f) := by
  obtain ⟨V,hv,hl⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper (I := ℕ) |>.pushforward e)
  have hv' : CutLaw (range e) i V :=
    ⟨hv,hl _ ((Ideal.finiteSet ℕ).eventually_of_forall fun m =>
      ⟨mem_range_self m,(p.sites m).2⟩),fun j hj => hl _ (p.finalSeg _ hj)⟩
  obtain ⟨f,b,w,_⟩ := hv'.prescribed_station h hi (M := fun _ _ => True)
    (fun _ => V.eventually_of_forall fun _ => trivial) (fun n _ => n+1)
    (fun _ : Unit => fun _ => True) (fun _ => V.eventually_of_forall fun _ => trivial)
  refine ⟨f,b,w,?_⟩
  intro A hA
  change {m | A (e m)}.Finite at hA
  change {m | A (f m)}.Finite
  refine ((hA.image e).preimage w.increasing.injective.injOn).subset ?_
  intro m hm
  obtain ⟨l,hl'⟩ := (w.sites m).1
  exact ⟨l,show A (e l) from hl'.symm ▸ (show A (f m) from hm),hl'⟩

end InfinitaryCombinatorics.PCF

/-!
# Persistence of the full first-gap data
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}

theorem FirstGapLadder.all_positive (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hi : Order.cof (Iio i) = ℵ₀)
    (hs : ∀ m, (k (e m)).IsSingular) :
    ∃ f b, range f ⊆ range e ∧ FirstGapLadder k μ S i t a f c ∧
      (∀ m, (k (f m)).IsSingular) ∧
      StationRowLadder k S i (fun _ _ => True) (fun n _ => n+1) f b ∧
      ∀ n, b (a+n) = c (n+1) := by
  obtain ⟨f,b,w,hf⟩ := p.screen h hi
  have hx (m) : f m ∈ S ∩ Iio i ∧ (k (f m)).IsSingular := by
    obtain ⟨l,hl⟩ := (w.sites m).1
    exact hl ▸ And.intro (p.sites l) (hs l)
  have hJ : ((Ideal.finiteSet ℕ).pushforward f).IsProper := Ideal.finiteSet_isProper.pushforward _
  have hw (n) := p.toStationRowLadder.slot_extension h.aleph hJ hf n
  have p' : StationRowLadder k S i (fun _ _ => True) (aboveSlot a) f c :=
    ⟨w.increasing,fun m => (hx m).1,w.finalSeg,w.tests,hw,
      fun U hu he => p.stable U hu (fun A hA => he _ (hf A hA))⟩
  refine ⟨f,b,range_subset_iff.mpr (fun l => (w.sites l).1),
    ⟨⟨p',p.higher,p.late,p.width⟩,p.later,p.first,p.address,p.lower,p.large⟩,
    fun m => (hx m).2,⟨w.increasing,fun m => (hx m).1,w.finalSeg,w.tests,w.actual,w.stable⟩,?_⟩
  intro n
  exact unique_tcf _ (w.actual (a+n)) (hw (n+1))

end InfinitaryCombinatorics.PCF

/-!
# A common finite cutoff for the entire first block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}

/-- The finitely many early rows can consume only finitely many
first-block cofinalities. Late rows all read beyond the block. -/
theorem FirstGapLadder.first_floor (p : FirstGapLadder k μ S i t a e c)
    (hb : ∀ n, b (a+n) = c (n+1)) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ n, b n ≠ finStep (k i) (r+1) := by
  classical
  have h (l : ℕ) : ∃ d : ℕ, ∀ r ≥ d, b l ≠ finStep (k i) (r+1) := by
    by_cases hl : b l < omegaStep (k i)
    · obtain ⟨d,hd⟩ := below_omegaStep hl
      exact ⟨d,fun r hr => (hd.trans_le ((finStep_strictMono _).monotone
        (Nat.succ_le_succ hr))).ne⟩
    exact ⟨0,fun r _ => ((finStep_lt_omegaStep _ _).trans_le (le_of_not_gt hl)).ne'⟩
  choose d hd using h
  refine ⟨(Finset.range a).sup d,?_⟩
  intro r hr l
  rcases lt_or_ge l a with hl | hl
  · exact hd l r ((Finset.le_sup (f := d) (Finset.mem_range.mpr hl)).trans hr)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [hb]
  exact ((finStep_lt_omegaStep _ _).trans ((lt_finStep_succ _ _).trans_le (p.late n).1)).ne'

end InfinitaryCombinatorics.PCF

/-!
# Omitted cofinalities force low coordinates over the original ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}

/-- A single ultra extension detecting failure would read the omitted
cofinality on one of the *same* earlier rows. -/
theorem StationRowLadder.low_of_omitted
    (w : StationRowLadder k S i (fun _ _ => True) (fun m _ => m+1) e b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hs : ∀ m, (k (e m)).IsSingular)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hv : ν.IsRegular) (ho : ∀ m < n, b m ≠ ν)
    {s : Point τ → Section (fun j => finStep (k j) (n+1))}
    (p : RowScale K s) {z : Point τ} (hz : Order.cof (Iio z) = ν)
    {g : Point δ → Ordinal.{u}} (hc : ScaleCut K s z g) :
    K.Eventually fun j => (g j).cof < k j := by
  by_contra hn
  obtain ⟨U,hu,hle,hg⟩ :=
    (SetIdeal.positive_iff_ultra K {j | ¬ (g j).cof < k j}).mp hn
  have he' : ((Ideal.finiteSet ℕ).pushforward e).Le U := fun A hA => hle _ (he A hA)
  have hs' : U.Eventually fun j => (k j).IsSingular :=
    he' _ ((Ideal.finiteSet ℕ).eventually_of_forall hs)
  obtain ⟨q,_,_⟩ := fundamental hz.symm
  obtain ⟨x⟩ := point_nonempty hv
  letI : Nonempty (Iio z) := ⟨q x⟩
  have hc' : ScaleCut U s z g := OrdinalProduct.ExactUpper.mono hc hle
  have p' : RowScale U s := by
    refine ⟨fun _ _ hx => hle _ (p.inc hx),fun y => ?_⟩
    obtain ⟨l,hl⟩ := p.cofinal y
    exact ⟨l,hle _ hl⟩
  obtain ⟨m,hm,ht⟩ := hc'.slot p' hu hk hs' hv hz (U.eventually_mono hg
    fun _ hj => le_of_not_gt hj)
  exact ho m hm (unique_tcf _ (w.stable U hu he' m) ht)

end InfinitaryCombinatorics.PCF

/-!
# Real below-base products from stationary scale cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}

open OrdinalProduct

/-- Normalize on the exceptional coordinates only. The exact bound,
including the prescribed initial segment of the scale, is unchanged
modulo K. Its actual cofinalities give a true K-product. -/
theorem ScaleCut.low_profile {s : Point τ → Section (fun j => finStep (k j) (n+1))}
    {z : Point τ} {g : Point δ → Ordinal.{u}}
    (hc : ScaleCut K s z g) (p : RowScale K s)
    (hj : K.IsProper) (hk : ∀ j, ℵ₀ < k j)
    (hv : ν.IsRegular) (hz : Order.cof (Iio z) = ν)
    (ha : ∀ ρ < k i, K.Eventually fun j => ρ < (g j).cof)
    (hl : K.Eventually fun j => (g j).cof < k j) :
    ∃ d, ScaleCut K s z d ∧
      (∀ j, (d j).cof.IsRegular ∧ (d j).cof < k j) ∧
      (∀ ρ < k i, K.Eventually fun j => ρ < (d j).cof) ∧
      HasTrueCofinality (frame (fun j => (d j).cof) K) (length ν) := by
  classical
  let P (j) := ℵ₀ < (g j).cof ∧ (g j).cof < k j
  let d (j) := if P j then g j else (ℵ₀ : Cardinal.{u}).ord
  have he : K.Eventually fun j => g j = d j :=
    K.eventually_mono (K.eventually_and (ha _ (hk i)) hl) fun _ h => (if_pos h).symm
  have hd : ScaleCut K s z d := ExactUpper.congr hc he
  have hsize (j) : ℵ₀ ≤ (d j).cof ∧ (d j).cof < k j := by
    by_cases hj : P j
    · simpa only [d,if_pos hj] using And.intro hj.1.le hj.2
    · simpa only [d,if_neg hj,isRegular_aleph0.cof_ord] using And.intro (le_refl ℵ₀) (hk j)
  obtain ⟨q,hq,_,hex⟩ := hd.subsequence p hv hz
  have hi : OrdinalProduct.Increasing K (fun x => ordinalRows s (q x).val) :=
    fun _ _ h => p.ord_inc (hq h)
  refine ⟨d,hd,fun j => ⟨⟨(hsize j).1,(Ordinal.cof_ord_cof _).ge⟩,(hsize j).2⟩,?_,
    hex.tcf hj hv hi (fun j => (hsize j).1)⟩
  exact fun ρ hρ => K.eventually_mono (K.eventually_and (ha _ hρ) he)
    fun _ h => h.1.trans_eq (congrArg Ordinal.cof h.2)

end InfinitaryCombinatorics.PCF

/-!
# All rows and arbitrary proper extensions, including the initial ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}

/-- A universal restriction on every EUB, together with actual
stationary witnesses for every prescribed scale and a true product. -/
structure FirstBlockCuts (k : Point δ → Cardinal.{u}) (i : Point δ) (K : Ideal (Point δ))
    (n : ℕ) (τ ν : Cardinal.{u}) : Prop where
  actual : HasTrueCofinality (frame (fun j => finStep (k j) (n+1)) K) (length τ)
  below : ν < τ
  all_low : ∀ s : Point τ → Section (fun j => finStep (k j) (n+1)), RowScale K s →
    ∀ z, Order.cof (Iio z) = ν → ∀ g, ScaleCut K s z g →
      K.Eventually fun j => (g j).cof < k j
  profiles : ∀ s : Point τ → Section (fun j => finStep (k j) (n+1)), RowScale K s →
    PcfProject.Stationary {z : Point τ | Order.cof (Iio z) = ν ∧
      ∃ g, ScaleCut K s z g ∧
        (∀ j, (g j).cof.IsRegular ∧ (g j).cof < k j) ∧
        (∀ ρ < k i, K.Eventually fun j => ρ < (g j).cof) ∧
        HasTrueCofinality (frame (fun j => (g j).cof) K) (length ν)}

theorem StationRowLadder.cuts_of_omitted
    (w : StationRowLadder k S i (fun _ _ => True) (fun m _ => m+1) e b)
    (h : CutRowData k μ G C) (hs : ∀ m, (k (e m)).IsSingular)
    (hj : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hv : ν.IsRegular) (hg : k i < ν) (hl : ν < b n) (ho : ∀ m < n, b m ≠ ν) :
    FirstBlockCuts k i K n (b n) ν := by
  have hI : ℵ₀ ≤ #(Point δ) := h.uncountable.le.trans (mk_ord_toType _).ge
  haveI : Infinite (Point δ) := infinite_iff.mpr hI
  obtain ⟨V,hV,_⟩ := w.read (n := 0) (m := 1) (fun _ => rfl)
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hV.strict_limit)
  have hsing := h.continuous.singular h.strict hlim h.uncountable (h.large i)
  have hc (ρ) (hρ : ρ < k i) : K.Eventually fun j => ρ < finStep (k j) (n+1) := by
    obtain ⟨j,hj,hj'⟩ := h.continuous i hlim _ hρ
    exact K.eventually_mono (he _ (w.finalSeg _ hj)) fun l h' =>
      (hj'.trans (h.strict h')).trans (lt_finStep_succ _ _)
  have hA j := finStep_regular (h.aleph j) n
  have ht : HasTrueCofinality (frame (fun j => finStep (k j) (n+1)) K) (length (b n)) :=
    w.slot_extension h.aleph hj he n
  refine ⟨ht,hl,fun _ p _ hz _ hg => w.low_of_omitted h.aleph hs he hv ho p hz hg,?_⟩
  intro s p
  refine PcfProject.stationary_mono ?_ (p.stationary_cuts hA (true_length_regular hA hj ht)
    hsing (h.size i) hc hv hg hl)
  rintro z ⟨hz,g,hg',ha⟩
  exact ⟨hz,hg'.low_profile p hj (fun j => h.uncountable.trans (h.large j)) hv hz ha
    (w.low_of_omitted h.aleph hs he hv ho p hz hg')⟩

end InfinitaryCombinatorics.PCF

/-!
# Stationary, simultaneous first-block omission on one Fréchet ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}

/-- No anchoring or two-block hypothesis. Both natural thresholds
precede the choice of station, ideal, row, cofinality, and scale. -/
structure SimultaneousFirstBlock (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (S : Set (Point δ)) (i t : Point δ) (a R : ℕ) (e : ℕ → Point δ)
    (c b : ℕ → Cardinal.{u}) : Prop extends FirstGapLadder k μ S i t a e c where
  singular : ∀ m, (k (e m)).IsSingular
  screen : StationRowLadder k S i (fun _ _ => True) (fun m _ => m+1) e b
  late_eq : ∀ n, b (a+n) = c (n+1)
  excluded : ∀ r ≥ R, ∀ n, b n ≠ finStep (k i) (r+1)
  cuts : ∀ K : Ideal (Point δ), K.IsProper → ((Ideal.finiteSet ℕ).pushforward e).Le K →
    ∀ n, ∀ r ≥ R, FirstBlockCuts k i K (a+n) (c (n+1)) (finStep (k i) (r+1))

theorem FirstGapLadder.simultaneous (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hi : Order.cof (Iio i) = ℵ₀)
    (hs : ∀ m, (k (e m)).IsSingular) :
    ∃ R f b, range f ⊆ range e ∧ SimultaneousFirstBlock k μ S i t a R f c b := by
  obtain ⟨f,b,hf,p',hs',w,hb⟩ := p.all_positive h hi hs
  obtain ⟨R,hR⟩ := p'.first_floor hb
  refine ⟨R,f,b,hf,p',hs',w,hb,hR,?_⟩
  intro K hj he n r hr
  rw [← hb]
  have hl : finStep (k i) (r+1) < b (a+n) := by
    rw [hb]
    exact (finStep_lt_omegaStep _ _).trans ((lt_finStep_succ _ _).trans_le (p.late n).1)
  exact w.cuts_of_omitted h hs' hj he (finStep_regular (h.aleph i) r)
    (lt_finStep_succ _ _) hl (fun m _ => hR r hr m)

theorem FiniteRowClub.stationary_first_block (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a R, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c b, horizontalRow k 0 t < μ ∧ SimultaneousFirstBlock k μ S i t a R e c b} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨a,ha⟩ := hf.stationary_scale_rigidity hm hd hu hk hb hg hc he hw hbad hS
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  let P (i : Point δ) (R : ℕ) := ∃ t e c b, horizontalRow k 0 t < μ ∧
    SimultaneousFirstBlock k μ S i t a R e c b
  have hst : PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧ ∃ R, P i R} := by
    refine PcfProject.stationary_mono ?_ ha
    rintro i ⟨hi,hi',hik,hcf',t,e,c,hl,p,_,hsing,_⟩
    obtain ⟨R,f,b,_,w⟩ := p.simultaneous h hi' hsing
    exact ⟨hi,hi',hik,hcf',R,t,f,c,b,hl,w⟩
  choose! g hg' using fun i (hi : i ∈ {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧ ∃ R, P i R}) => hi.2.2.2.2
  obtain ⟨R,T,hT,hs,heq⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hst
  refine ⟨a,R,PcfProject.stationary_mono ?_ hs⟩
  intro l hl
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hT hl
  have hx : P l R := (show g l = R from heq hl) ▸ hg' _ (hT hl)
  exact ⟨h₁,h₂,h₃,h₄,hx⟩

end InfinitaryCombinatorics.PCF
