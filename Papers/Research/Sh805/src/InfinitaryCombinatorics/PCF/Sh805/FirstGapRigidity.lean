import InfinitaryCombinatorics.PCF.Sh805.GapMeshTransfer

/-!
# A no-holes prefix count forces an eventual fixed translation
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

/-- The comparison is with the *entire prefix*, not with an adjacent
pair. Repetitions and arbitrary initial values are allowed. -/
theorem prefix_translation {L : Type*} [LinearOrder L] {f g : ℕ → L}
    {a R : ℕ} (hf : StrictMono f) (hl : ∀ n ≥ a, f n ≤ g n)
    (hp : ∀ n ≥ a, ∀ r ≥ R, f r ≤ g n → ∃ m ≤ n, g m = f r) :
    ∃ d ≤ R, ∃ b, ∀ n ≥ b, g n = f (n+d) := by
  classical
  have he (m) : ∃ b, ∀ r ≥ b, g m ≠ f r := by
    by_cases hx : ∃ j, g m = f j
    · obtain ⟨j,hj⟩ := hx
      exact ⟨j+1,fun r hr => fun h => (hf (show j < r from hr)).ne (hj.symm.trans h)⟩
    exact ⟨0,fun r _ heq => hx ⟨r,heq⟩⟩
  choose cut hc using he
  let b := max (max R a) ((Finset.range (a+1)).sup cut)
  have ha : a ≤ b := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR : R ≤ b := le_trans (le_max_left _ _) (le_max_left _ _)
  have halt (m r) (hm : m ≤ a) (hr : b ≤ r) : g m ≠ f r :=
    hc m r (le_trans (Finset.le_sup (f := cut) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hm))) ((le_max_right _ _).trans hr))
  let Cap (n d : ℕ) := ∀ m, a ≤ m → m ≤ n → g m < f (n+d+1)
  have init (n) (hn : a ≤ n) : g n < f (n+R+1) := by
    by_contra! hh
    have hmem (j : Fin (n+2)) : ∃ m : Fin (n+1), g m.val = f (R+j.val) := by
      obtain ⟨m,hm,hm'⟩ := hp n hn (R+j.val) (by omega)
        ((hf.monotone (show R+j.val ≤ n+R+1 by omega)).trans hh)
      exact ⟨⟨m,by omega⟩,hm'⟩
    choose w hw using hmem
    have hw' : Function.Injective w := by
      intro x y hxy
      exact Fin.ext (Nat.add_left_cancel (hf.injective
        ((hw x).symm.trans ((congrArg (fun z : Fin (n+1) => g z.val) hxy).trans (hw y)))))
    have hcard := Fintype.card_le_of_injective w hw'
    simp only [Fintype.card_fin] at hcard
    omega
  let D := {d | ∃ n ≥ b, Cap n d}
  have hR' : R ∈ D :=
    ⟨b,le_rfl,fun m hm hmb => (init _ hm).trans_le (hf.monotone (by omega))⟩
  obtain ⟨d,hd,hmin⟩ := wellFounded_lt.has_min D ⟨R,hR'⟩
  have hle : d ≤ R := le_of_not_gt (hmin _ hR')
  obtain ⟨k,hk,hd⟩ := hd
  have extend (n) (hn : k ≤ n) (hc' : Cap n d) : g (n+1) = f (n+1+d) := by
    have key (r) (hr : n+1+d ≤ r) (h : f r ≤ g (n+1)) : g (n+1) = f r := by
      obtain ⟨m,hm,he⟩ := hp _ (show a ≤ n+1 by omega) r (by omega) h
      have hma : a < m := lt_of_not_ge fun hma => halt m r hma (by omega) he
      have hmn : ¬ m ≤ n := fun hmn =>
        ((hc' m hma.le hmn).trans_le (hf.monotone (show n+d+1 ≤ r by omega))).ne he
      rwa [show m = n+1 by omega] at he
    apply key _ le_rfl
    by_contra! ht
    have hd' : 0 < d := by
      by_contra! he
      exact ht.not_ge (by simpa [show d = 0 by omega] using hl (n+1) (by omega))
    refine hmin (d-1) ?_ (by omega)
    refine ⟨n+1,by omega,fun m hma hm => ?_⟩
    rw [show n+1+(d-1)+1 = n+1+d by omega]
    rcases hm.eq_or_lt with he|hlt
    · exact he ▸ ht
    exact (hc' _ hma (by omega)).trans_le (hf.monotone (by omega))
  have all (n) (hn : k ≤ n) : Cap n d := by
    induction n,hn using Nat.le_induction with
    | base => exact hd
    | succ n hn ih =>
      intro m hma hm
      rcases hm.eq_or_lt with he|hlt
      · rw [he,extend n hn ih]
        exact hf (Nat.lt_succ_self _)
      exact (ih m hma (by omega)).trans_le (hf.monotone (by omega))
  refine ⟨d,hle,k+1,fun n hn => ?_⟩
  obtain _|n := n
  · omega
  exact extend n (by omega) (all _ (by omega))

end InfinitaryCombinatorics.PCF

/-!
# A missing reading forces a stationary family of genuinely low scale cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J K : Ideal I} {A k : I → Cardinal.{u}}
  {χ τ ν : Cardinal.{u}} {s : Point τ → Section A} {z : Point τ} {g : I → Ordinal.{u}}

/-- The universal clause is about every proper cut of every already
chosen scale. The stationary clause supplies actual cuts, so low
cofinality is not a vacuous restriction. -/
structure ForcedLowCuts (J K : Ideal I) (k : I → Cardinal.{u}) (n : ℕ) (χ τ ν : Cardinal.{u}) :
    Prop where
  actual : HasTrueCofinality (frame (fun j => finStep (k j) (n+1)) J) (length τ)
  reading : HasTrueCofinality (frame (fun j => finStep (k j) (n+1)) K) (length τ)
  below : ν < τ
  omitted : ∀ m < n, ¬ HasTrueCofinality (frame (fun j => finStep (k j) (m+1)) K) (length ν)
  all_low : ∀ s : Point τ → Section (fun j => finStep (k j) (n+1)), RowScale K s →
    ∀ z, Order.cof (Iio z) = ν → ∀ g, ScaleCut K s z g →
      K.Eventually fun j => (g j).cof < k j
  original : ∀ s : Point τ → Section (fun j => finStep (k j) (n+1)), RowScale J s →
    PcfProject.Stationary {z : Point τ | Order.cof (Iio z) = ν ∧
      ∃ g, ScaleCut J s z g ∧ (∀ ρ < χ, J.Eventually fun j => ρ < (g j).cof) ∧
        K.Eventually fun j => (g j).cof < k j}
  realized : ∀ s : Point τ → Section (fun j => finStep (k j) (n+1)), RowScale K s →
    PcfProject.Stationary {z : Point τ | Order.cof (Iio z) = ν ∧
      ∃ g, ScaleCut K s z g ∧ (∀ ρ < χ, K.Eventually fun j => ρ < (g j).cof) ∧
        K.Eventually fun j => (g j).cof < k j}

theorem forced_low_cuts [Infinite I] {n : ℕ}
    (hj : J.IsProper) (he : J.Le K) (hu : K.IsUltrafilterDual) (hk : ∀ j, ℵ₀ ≤ k j)
    (hs : K.Eventually fun j => (k j).IsSingular)
    (hm : χ.IsSingular) (hi : #I < χ) (hc : ∀ ρ < χ, J.Eventually fun j => ρ < k j)
    (hr : ν.IsRegular) (hg : χ < ν) (hl : ν < τ)
    (ha : HasTrueCofinality (frame (fun j => finStep (k j) (n+1)) J) (length τ))
    (ht : HasTrueCofinality (frame (fun j => finStep (k j) (n+1)) K) (length τ))
    (ho : ∀ m < n, ¬ HasTrueCofinality (frame (fun j => finStep (k j) (m+1)) K) (length ν)) :
    ForcedLowCuts J K k n χ τ ν := by
  have all_low (s : Point τ → Section (fun j => finStep (k j) (n+1))) (p : RowScale K s)
      z (hz : Order.cof (Iio z) = ν) g (h : ScaleCut K s z g) :
      K.Eventually fun j => (g j).cof < k j := by
    refine (hu.eventually_or_eventually_not _).resolve_right fun h' => ?_
    obtain ⟨m,hm',ht'⟩ := h.slot p hu hk hs hr hz (K.eventually_mono h' fun _ he => le_of_not_gt he)
    exact ho m hm' ht'
  have hA j := finStep_regular (hk j) n
  refine ⟨ha,ht,hl,ho,all_low,?_,fun s p => ?_⟩
  · intro s p
    have hst := p.stationary_cuts hA (true_length_regular hA hj ha)
      hm hi (fun ρ hρ => J.eventually_mono (hc _ hρ) fun _ h => h.trans (lt_finStep_succ _ _))
      hr hg hl
    have hp : RowScale K s := by
      refine ⟨fun _ _ hx => he _ (p.inc hx),fun b => ?_⟩
      obtain ⟨x,hx⟩ := p.cofinal b
      exact ⟨x,he _ hx⟩
    refine PcfProject.stationary_mono ?_ hst
    rintro z ⟨hz,g,hex,hc'⟩
    obtain ⟨q,_,_⟩ := fundamental hz.symm
    obtain ⟨x⟩ := point_nonempty hr
    letI : Nonempty (Iio z) := ⟨q x⟩
    exact ⟨hz,g,hex,hc',all_low s hp z hz g (ExactUpper.mono hex he)⟩
  have hst := p.stationary_cuts hA (true_length_regular hA hu.isProper ht)
    hm hi (fun ρ hρ => K.eventually_mono (he _ (hc ρ hρ)) fun _ h => h.trans (lt_finStep_succ _ _))
    hr hg hl
  refine PcfProject.stationary_mono ?_ hst
  rintro z ⟨hz,g,he,ha⟩
  exact ⟨hz,g,he,ha,all_low s p z hz g he⟩

end InfinitaryCombinatorics.PCF

/-!
# Actual addresses of an eventually translated row sequence
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}

/-- A *single* original station s accounts for all sufficiently late
values. Its finite offset d from t is independent of n and the law. -/
def GapAnchor (k : Point δ → Cardinal.{u}) (t : Point δ)
    (a : ℕ) (c : ℕ → Cardinal.{u}) : Prop :=
  ∃ s ≥ t, ∃ d b : ℕ, k s = finStep (k t) d ∧
    horizontalRow k 0 s = horizontalRow k 0 t ∧
    ∀ n ≥ b, c (n+1) = finStep (k s) (a+n+1)

theorem FirstGapLadder.anchor (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) {d b : ℕ}
    (he : ∀ n ≥ b, c (n+1) = finStep (k t) (a+n+d+1)) :
    GapAnchor k t a c := by
  have eq (n) : c (n+1) = finStep (k t) (a+n+d+1) →
      c (n+1) = finStep (finStep (k t) d) (a+n+1) := by
    intro hn
    rw [hn,show a+n+d+1 = a+n+1+d by omega]
    exact Function.iterate_add_apply _ _ _ _
  obtain ⟨s,hst,haddr⟩ := p.address b
    ((he b le_rfl).trans_lt (finStep_lt (h.below t) h.singular _))
  have hs : k s = finStep (k t) d :=
    (finStep_strictMono_base _).injective (haddr.symm.trans (eq b (he b le_rfl)))
  refine ⟨s,hst,d,b,hs,?_,fun n hn => (eq n (he n hn)).trans
    (congrArg (fun β => finStep β (a+n+1)) hs.symm)⟩
  change Order.succ (omegaStep (k s)) = Order.succ (omegaStep (k t))
  exact congrArg Order.succ (le_antisymm
    (omegaStep_le (hs.trans_lt (finStep_lt_omegaStep _ _)) (omegaStep_singular (h.aleph t)))
    (omegaStep_le ((h.strict.monotone hst).trans_lt (lt_omegaStep _))
      (omegaStep_singular (h.aleph s))))

theorem FirstGapLadder.prefix_omission (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hn : ¬ GapAnchor k t a c)
    (hu : U.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le U) (R : ℕ) :
    ∃ n ≥ R, ∃ r ≥ R, finStep (k t) (r+1) < c (n+1) ∧
      ∀ m < a+n, ¬ HasTrueCofinality (frame (fun j => finStep (k j) (m+1)) U)
        (length (finStep (k t) (r+1))) := by
  classical
  choose g _ hg using fun m : ℕ =>
    ultra_tcf_indexed (fun j => finStep_regular (h.aleph j) m) hu
  have hcg (n : ℕ) : g (a+n) = c (n+1) :=
    unique_tcf _ (hg (a+n)) (p.stable U hu he (n+1))
  let f r := finStep (k t) (r+1)
  have hf : StrictMono f := fun _ _ hlt => finStep_strictMono _ (Nat.succ_lt_succ hlt)
  have low (m) (hm : a+R ≤ m) : f m ≤ g m := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right a R).trans hm)
    rw [hcg]
    exact p.lower _
  by_contra bad
  have cover (m) (hm : a+R ≤ m) (r) (hr : R ≤ r) (hl : f r ≤ g m) :
      ∃ j ≤ m, g j = f r := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right a R).trans hm)
    rcases hl.eq_or_lt with h'|h'
    · exact ⟨a+n,le_rfl,h'.symm⟩
    by_contra! missing
    exact bad ⟨n,by omega,r,hr,h'.trans_eq (hcg n),
      fun j hj ht => missing _ hj.le (unique_tcf _ (hg j) ht)⟩
  obtain ⟨d,_,b,hb⟩ := prefix_translation hf low cover
  exact hn (p.anchor h (d := d) (b := b) fun n h' =>
    (hcg n).symm.trans (hb _ (h'.trans (Nat.le_add_left _ _))))

end InfinitaryCombinatorics.PCF

/-!
# Unbounded forced stationary defects at every extension of the original ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}

/-- The law U is arbitrary and is not changed after the missing
cofinality has been found. The original Fréchet readings remain in c. -/
def GapCutOmission (k : Point δ → Cardinal.{u}) (i t : Point δ)
    (a : ℕ) (e : ℕ → Point δ) (c : ℕ → Cardinal.{u}) : Prop :=
  ∀ U : Ideal (Point δ), U.IsUltrafilterDual → ((Ideal.finiteSet ℕ).pushforward e).Le U →
    ∀ R : ℕ, ∃ n ≥ R, ∃ r ≥ R,
      ForcedLowCuts ((Ideal.finiteSet ℕ).pushforward e) U k (a+n) (k i) (c (n+1)) (finStep (k t) (r+1))

theorem FirstGapLadder.rigidity (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hs : ∀ m, (k (e m)).IsSingular) :
    GapAnchor k t a c ∨ GapCutOmission k i t a e c := by
  classical
  refine or_iff_not_imp_left.mpr fun hn U hu he R => ?_
  have hi : ℵ₀ ≤ #(Point δ) := h.uncountable.le.trans (mk_ord_toType _).ge
  haveI : Infinite (Point δ) := infinite_iff.mpr hi
  obtain ⟨V,hV,_⟩ := p.toStationRowLadder.read (n := 0) (m := 0) (fun _ => rfl)
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hV.strict_limit)
  have hsing := h.continuous.singular h.strict hlim h.uncountable (h.large i)
  have hc (ρ) (hρ : ρ < k i) : ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => ρ < k j := by
    obtain ⟨j,hj,hj'⟩ := h.continuous i hlim _ hρ
    exact ((Ideal.finiteSet ℕ).pushforward e).eventually_mono (p.finalSeg _ hj) fun _ h' => hj'.trans (h.strict h')
  obtain ⟨n,hn',r,hr,hl,ho⟩ := p.prefix_omission h hn hu he R
  have hs' : U.Eventually fun j => (k j).IsSingular :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall hs)
  exact ⟨n,hn',r,hr,forced_low_cuts (Ideal.finiteSet_isProper.pushforward _) he hu h.aleph hs' hsing (h.size i) hc
    (finStep_regular (h.aleph t) r) ((h.strict p.later).trans (lt_finStep_succ _ _))
    hl (p.actual (n+1)) (p.stable U hu he (n+1)) ho⟩

end InfinitaryCombinatorics.PCF

/-!
# First-gap alternatives for the unmodified Sh:805 inputs
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}

theorem FiniteRowClub.stationary_scale_rigidity (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ S i t a e c ∧
          GapMeshTransfer k i t a e (c 0) ∧ (∀ m, (k (e m)).IsSingular) ∧
          (GapAnchor k t a c ∨ GapCutOmission k i t a e c)} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨T,ht,_,hs⟩ := hf.trace_plateau hd hu hk hg hc hw h.system hS
  obtain ⟨a,ha⟩ := hf.stationary_thick_transfer hm hd hu hk hb hg hc he hw hbad hs.stationary
  refine ⟨a,PcfProject.stationary_mono ?_ ha⟩
  rintro i ⟨hi,hi',hik,hcf,t,e,c,hl,p,hmsh⟩
  have hsing (m) := hs.singular _ (p.sites m).1
  exact ⟨strictLimitPoints_mono ht hi,hi',hik,hcf,t,e,c,hl,
    ⟨p.toStrictBlockLadder.monotone ht,p.later,p.first,p.address,p.lower,p.large⟩,
    hmsh,hsing,p.rigidity h hsing⟩

end InfinitaryCombinatorics.PCF
