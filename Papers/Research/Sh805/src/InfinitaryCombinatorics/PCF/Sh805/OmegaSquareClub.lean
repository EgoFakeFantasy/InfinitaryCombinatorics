import InfinitaryCombinatorics.PCF.Sh805.ForwardClub

/-!
# Simultaneous exclusion of a recipient ω-block

On almost every source site the high entries cannot lie in a
generator indexed by a high pure label from the chosen ω-block
below or at the terminal cap. This is a fibrewise statement;
there is no uniform threshold in the original law.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {k : I → Cardinal.{u}}
  {U : Ideal I} {τ χ : Cardinal.{u}} {B : Cardinal.{u} → Set (I × ℕ)}

theorem HeightTrap.pure_block_exit
    (h : HeightTrap (rowArray k) (fun i n => (i,n+1)) U B τ)
    (hs : χ.IsSingular) (hp : pseudopower χ = Order.succ χ)
    (hr : τ.IsRegular) (hne : Order.succ χ ≠ τ) :
    U.Eventually fun j => ∃ d : ℕ, ∀ n ≥ d, ∀ t,
      finStep (k t) (n+1) ≤ τ → (j,n+1) ∈ B (finStep (k t) (n+1)) →
      omegaStep (k t) ≠ χ := by
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · obtain ⟨ξ,hξ,he⟩ := (h.generates.generates _).tail_of_minimal_pp hs h.regular h.prog hp
    obtain ⟨m,hm⟩ := uniform_finStep_cross ξ
    apply U.eventually_mono (h.avoid _ hlt)
    rintro j ⟨d,hd⟩
    refine ⟨max m d,fun n hn t _ hmem hχ => ?_⟩
    have hhigh : (t,n+1) ∈ B (Order.succ χ) := he (t,n+1)
      (hm n ((le_max_left _ _).trans hn) _ (hξ.trans_eq hχ.symm))
      ((finStep_lt_omegaStep _ _).trans_eq hχ)
    exact hd n ((le_max_right _ _).trans hn) (h.generates.transitive _ _ hhigh hmem)
  have ht' : τ < χ := lt_of_le_of_ne (Order.lt_succ_iff.mp hlt) fun h' =>
    hs.not_isRegular (h' ▸ hr)
  obtain ⟨m,hm⟩ := uniform_finStep_cross τ
  exact U.eventually_mono h.enter fun _ _ =>
    ⟨m,fun n hn t hτ _ hχ => hτ.not_gt (hm n hn _ (ht'.trans_eq hχ.symm))⟩

end InfinitaryCombinatorics.PCF

/-!
# Excluding any finite run of contiguous ω-blocks

Only the ω-blocks met by the original sequence require a pp
calculation. At an empty block the exclusion is automatic.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {k : I → Cardinal.{u}}
  {U : Ideal I} {τ χ : Cardinal.{u}} {B : Cardinal.{u} → Set (I × ℕ)}

theorem HeightTrap.pure_iterate_exit
    (h : HeightTrap (rowArray k) (fun i n => (i,n+1)) U B τ)
    (hχ : ℵ₀ ≤ χ) (hk : ∀ i, ℵ₀ ≤ k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hr : τ.IsRegular) (hn : τ ∉ range (fun t => Order.succ (omegaStep (k t)))) (m : ℕ) :
    U.Eventually fun j => ∃ d : ℕ, ∀ n ≥ d, ∀ t,
      χ ≤ k t → finStep (k t) (n+1) ≤ τ → (j,n+1) ∈ B (finStep (k t) (n+1)) →
      omegaStep^[m] χ ≤ k t := by
  induction m with
  | zero => exact U.eventually_mono h.enter fun _ _ => ⟨0,fun _ _ _ ht _ _ => ht⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    let α := omegaStep^[m] χ
    have hα : ℵ₀ ≤ α := by
      have hinc : ∀ n : ℕ, ℵ₀ ≤ omegaStep^[n] χ := by
        intro n
        induction n with
        | zero => exact hχ
        | succ n h' =>
          rw [Function.iterate_succ_apply']
          exact h'.trans (lt_omegaStep _).le
      exact hinc m
    have hexit : U.Eventually fun j => ∃ d : ℕ, ∀ n ≥ d, ∀ t,
        finStep (k t) (n+1) ≤ τ → (j,n+1) ∈ B (finStep (k t) (n+1)) →
          omegaStep (k t) ≠ omegaStep α := by
      by_cases ex : ∃ s, omegaStep (k s) = omegaStep α
      · obtain ⟨s,hs⟩ := ex
        rw [← hs]
        exact h.pure_block_exit (omegaStep_singular (hk s)) (hw s) hr (fun e => hn ⟨s,e⟩)
      exact U.eventually_mono h.enter fun _ _ => ⟨0,fun _ _ t _ _ e => ex ⟨t,e⟩⟩
    apply U.eventually_mono (U.eventually_and ih hexit)
    rintro j ⟨⟨d,hd⟩,⟨d',hd'⟩⟩
    refine ⟨max d d',fun n hle t ht hv hb => le_of_not_gt fun hlt => ?_⟩
    have hm : α ≤ k t := hd n ((le_max_left _ _).trans hle) t ht hv hb
    exact hd' n ((le_max_right _ _).trans hle) t hv hb
      (le_antisymm (omegaStep_le hlt (omegaStep_singular hα)) (omegaStep_monotone hm))

end InfinitaryCombinatorics.PCF

/-!
# Actual pure rows over all final laws on the retained sites

Both sides use the same row generator. The pure cofinality
need not equal the terminal cofinality.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)}

def BlockScreen (k : Point δ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (τ χ α : Cardinal.{u})
    (j : Point δ) (n : ℕ) : Prop :=
  (j,n+1) ∈ B τ ∧ ∀ t,
    χ ≤ k t → finStep (k t) (n+1) ≤ τ → (j,n+1) ∈ B (finStep (k t) (n+1)) →
      α ≤ k t

theorem CutLaw.read_screen (h : CutLaw X i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) X ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hB : JechSystem (rowArray k) B) (hlt : τ < μ)
    {α : Cardinal.{u}} {n : ℕ} (he : ∀ j ∈ X, BlockScreen k B τ (k i) α j n)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν)) :
    ν ≤ τ ∧ ∃ t, α ≤ k t ∧ finStep (k t) (n+1) = ν := by
  have he' : U.Eventually (· ∈ X) := U.eventually_mono h.sites fun _ hj => hj.1
  have hle := pairedRow_le_of_generator hk hp hB h.ultra ht
    (U.eventually_mono he' fun j hj => (he j hj).1)
  obtain ⟨t,ht'⟩ := hr n ν (hle.trans_lt hlt) ⟨U,h.ultra,fun hn =>
    (h.ultra.small_iff_not_eventually _).mp hn he',ht⟩
  change finStep (k t) (n+1) = ν at ht'
  have hlo := h.lower hc hg hi hs (fun j => finStep_regular (hk j) n)
    (fun _ => lt_finStep_succ _ n) ht
  have hti : k i ≤ k t := le_of_not_gt fun hti =>
    (finStep_lt hti hs (n+1)).not_ge (hlo.le.trans_eq ht'.symm)
  refine ⟨hle,t,?_,ht'⟩
  by_contra hn
  apply h.ultra.1.not_eventually_false
  exact U.eventually_mono (U.eventually_and he' (pairedRow_generator hk hp hB h.ultra ht))
    fun j hj => hn ((he j hj.1).2 t hti (ht'.trans_le hle) (ht'.symm ▸ hj.2))

end InfinitaryCombinatorics.PCF

/-!
# Arbitrarily distant recipients of actual constant-height rows

The cofinal source set and its height threshold can depend on
the finite number of ω-blocks to clear. The strict upper bound is
the original illegal value, not the value of a changed terminal law.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)}

def PureEscapeWindow (k : Point δ → Cardinal.{u}) (C : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (m : ℕ) : Prop :=
  ∃ X ⊆ C ∩ Iio i, i ∈ StrictLimitPoints X ∧
    ∃ d, ∀ n ≥ d, ∀ V, CutLaw X i V → ∀ ν,
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length ν) →
        ν < τ ∧ ∃ t, omegaStep^[m] (k i) ≤ k t ∧ finStep (k t) (n+1) = ν

theorem CutLaw.pure_escape_window (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hcf : Order.cof (Iio i) ≠ ℵ₀) (hlt : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0))
    (m : ℕ) : PureEscapeWindow k C i τ m := by
  obtain ⟨B,hB⟩ := jech_9_5 (rowArray_regular hk) (rowArray_progressive hk hp)
  have hf := raw_height_trap hk hp hw hB h.ultra ht
  obtain ⟨τ',hτ',hτ⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) h.ultra
  have hh := hf.pure_iterate_exit (hk i) hk hw (unique_tcf _ hτ ht ▸ hτ') hn m
  have hgood : U.Eventually fun j => ∃ d, ∀ n ≥ d,
      BlockScreen k B τ (k i) (omegaStep^[m] (k i)) j n := by
    apply U.eventually_mono (U.eventually_and hf.enter hh)
    rintro j ⟨⟨d,hd⟩,⟨l,hl⟩⟩
    exact ⟨max d l,fun n hn => ⟨hd n ((le_max_left _ _).trans hn),
      hl n ((le_max_right _ _).trans hn)⟩⟩
  obtain ⟨X,hX,ha,d,hd⟩ := h.bound_fibre hx.1 hcf hgood
  obtain ⟨l,hl⟩ := bounded_finStep_height τ
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx)
  refine ⟨X,hX,ha,max d l,?_⟩
  intro n hle V hv ν hν
  obtain ⟨hcap,t,ht',heq⟩ := hv.read_screen hk hp hc hg hi hs
    (fun n ρ hρ hsup => hr n ρ hρ (hsup.mono (fun _ hj => (hX hj).1)))
    hB hlt (hd n ((le_max_left _ _).trans hle)) hν
  exact ⟨lt_of_le_of_ne hcap (fun e => hl n ((le_max_right _ _).trans hle) _ (heq.trans e)),
    t,ht',heq⟩

end InfinitaryCombinatorics.PCF

/-!
# A strict ω² lower bound for any nonterminal value

The only local assumption on the law is that it sees every tail
below the uncountably cofinal cut. In particular the illegal
value need not be least, or have a scale modulo bounded sets.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)}

theorem PureEscapeWindow.recipient {m : ℕ} (h : PureEscapeWindow k C i τ m)
    (hk : ∀ j, ℵ₀ ≤ k j) :
    ∃ t, omegaStep^[m] (k i) ≤ k t ∧ k t < τ := by
  obtain ⟨X,hx,ha,d,hd⟩ := h
  obtain ⟨V,hv,hle⟩ := exists_ultrafilterDual_ideal_extending _ (strict_cut_proper ha)
  have hi := (cutWindow.law hv hle
    (show X ⊆ X ∩ Iio i from fun _ hj => ⟨hj,(hx hj).2⟩)).1
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => d))
    (fun j => finStep_regular (hk j) d) hv
  obtain ⟨hlt,t,ht',he⟩ := hd d le_rfl V hi ν ht
  exact ⟨t,ht',((lt_finStep_succ _ _).trans_eq he).trans hlt⟩

theorem CutLaw.omegaSquare_lt (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hcf : Order.cof (Iio i) ≠ ℵ₀) (hlt : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0)) :
    omegaSquareStep (k i) < τ := by
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx)
  have hr' (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  obtain ⟨ν,hν,hν'⟩ := ultra_tcf_indexed hr' h.ultra
  have hτ : τ.IsRegular := unique_tcf _ hν' ht ▸ hν
  have hω := (hk i).trans_lt (h.lower hc hg hi hs hr' (base_lt_horizontalRow k 0) ht)
  let a (m : ULift.{u} ℕ) := omegaStep^[m.down] (k i)
  have hlt' (m : ULift.{u} ℕ) : a m < τ := by
    obtain ⟨t,hl,hu⟩ :=
      (h.pure_escape_window hk hp hc hg hx hs hw hr hcf hlt ht hn m.down).recipient hk
    exact hl.trans_lt hu
  have hsup : (⨆ m, a m) < τ := iSup_lt_of_lt_cof_ord
    (by simpa only [mk_uLift,mk_nat,lift_aleph0,hτ.cof_ord] using hω) hlt'
  exact lt_of_le_of_lt (ciSup_le fun n =>
    le_ciSup (f := a) Cardinal.bddAbove_of_small (ULift.up n)) hsup

end InfinitaryCombinatorics.PCF

/-!
# At all remaining low cuts the original law has a stable support

The least illegal value is needed only to keep a large set
for the original law, not for the cofinality conclusion.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)}

theorem CutLaw.small_value (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hlt : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0))
    (ha : TerminalAlternative k C i U τ) (hle : τ ≤ omegaSquareStep (k i)) :
    Order.cof (Iio i) = ℵ₀ ∧ ∃ Y ⊆ C, U.Eventually (· ∈ Y) ∧ ExactTerminalAt k Y i τ := by
  refine ⟨Classical.byContradiction fun hcf =>
    hle.not_gt (h.omegaSquare_lt hk hp hc hg hx hs hw hr hcf hlt ht hn),?_⟩
  rcases ha with h'|⟨_,_,_,_,_,_,he,hg'⟩
  · exact h'
  exact (he.2.2.2.1.not_ge (hle.trans (ciSup_le fun n => (hg' n).le))).elim

end InfinitaryCombinatorics.PCF

/-!
# An ω² divide at stationary source cuts

No global conclusion is asserted. In the low case we keep
the actual sites and the original law; in the uncountable
case the cofinal pure windows may change with the bound.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

theorem FiniteRowClub.stationary_square_of_failure (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧
      (∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) E ρ →
        ρ ∈ range (fun j => finStep (k j) (n+1))) ∧
      PcfProject.Stationary {i | i ∈ StrictLimitPoints E ∧ (k i).IsSingular ∧
        ∃ S ⊆ E, IsClub S ∧ i ∈ StrictLimitPoints S ∧
        ∃ τ < μ, τ ∉ range (horizontalRow k 0) ∧ k i < τ ∧
        (∀ ν < τ, OnSupport (horizontalRow k 0) S ν → ν ∈ range (horizontalRow k 0)) ∧
        ∃ U, CutLaw S i U ∧
          HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) ∧
          TerminalAlternative k S i U τ ∧
          (τ ≤ omegaSquareStep (k i) → Order.cof (Iio i) = ℵ₀ ∧
            ∃ Y ⊆ S, U.Eventually (· ∈ Y) ∧ ExactTerminalAt k Y i τ) ∧
          (Order.cof (Iio i) ≠ ℵ₀ → omegaSquareStep (k i) < τ ∧
            ∀ m : ℕ, PureEscapeWindow k S i τ m) ∧
          (Order.succ (omegaStep (k i)) < τ ∨
            ∃ m, τ = finStep (k i) (m+1) ∧ TerminalStair k S i U m)} := by
  obtain ⟨E,heA,hE,hr,hstat⟩ :=
    hf.stationary_forward_of_failure hm hd hu hk hb hg hc he hw hbad hA
  refine ⟨E,heA,hE,hr,PcfProject.stationary_mono ?_ hstat⟩
  rintro i ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,ha,hcase⟩
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hr' (n : ℕ) (ρ) (hl : ρ < μ)
      (hsup : OnSupport (fun j => finStep (k j) (n+1)) S ρ) :=
    hr n ρ hl (hsup.mono hsub)
  exact ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,ha,
    hU.small_value h0 hp hc hg hx hs hw hr' ht hτ hn ha,
    fun hcf => ⟨hU.omegaSquare_lt h0 hp hc hg hx hs hw hr' hcf ht hτ hn,
      hU.pure_escape_window h0 hp hc hg hx hs hw hr' hcf ht hτ hn⟩,hcase⟩

end InfinitaryCombinatorics.PCF
