import InfinitaryCombinatorics.PCF.SlabClub
import InfinitaryCombinatorics.PCF.StationaryRowEscapes

/-!
# An actual missing terminal cofinality on a final filter at a cut

The bad value here is below the original singular and is not any
terminal label. The law contains every cofinal tail below the cut;
we do not start from an upper estimate on an initial product.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)}

/-- A legal tail law at i, concentrated on the prescribed sites. -/
structure CutLaw (C : Set (Point δ)) (i : Point δ) (U : Ideal (Point δ)) : Prop where
  ultra : U.IsUltrafilterDual
  sites : U.Eventually (C ∩ Iio i : Set (Point δ))
  finalSeg : ∀ j < i, U.Eventually fun t => j < t

theorem CutLaw.lower (h : CutLaw C i U) (hc : ContinuousBelow k)
    (hg : StrictMono k) (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    {a : Point δ → Cardinal.{u}} (hr : ∀ j, (a j).IsRegular) (hb : ∀ j, k j < a j)
    (ht : HasTrueCofinality (frame a U) (length ν)) : k i < ν := by
  obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed hr h.ultra
  have hv : ν.IsRegular := unique_tcf _ hρ' ht ▸ hρ
  refine lt_of_le_of_ne (le_of_not_gt ?_) (fun heq => hs.2 (heq.symm ▸ hv).cof_ord)
  intro hn
  obtain ⟨j,hj,hk⟩ := hc i hi _ hn
  have ha : OnSupport a {t | j < t} ν :=
    ⟨U,h.ultra,fun hh => (h.ultra.small_iff_not_eventually _).mp hh (h.finalSeg _ hj),ht⟩
  obtain ⟨t,ht',hle⟩ := ha.lower hr
  exact hle.not_gt (hk.trans ((hg ht').trans (hb t)))

theorem CutLaw.pure (h : CutLaw C i U) (hm : μ.IsSingular)
    (hk : ∀ j, ℵ₀ ≤ k j) (hb : ∀ j, k j < μ)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (n : ℕ) (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν)) :
    finStep (k i) (n+1) ≤ ν := by
  by_cases hv : ν < μ
  · obtain ⟨j,hj⟩ := hr n ν hv ⟨U,h.ultra,fun hn =>
      (h.ultra.small_iff_not_eventually _).mp hn
        (U.eventually_mono h.sites fun _ ht' => ht'.1),ht⟩
    have hl := h.lower hc hg hi hs (fun j => finStep_regular (hk j) n)
      (fun _ => lt_finStep_succ _ n) ht
    have hij : i ≤ j := le_of_not_gt fun hji =>
      (finStep_lt (hg hji) hs (n+1)).not_ge (hl.le.trans_eq hj.symm)
    exact ((finStep_strictMono_base _).monotone (hg.monotone hij)).trans_eq hj
  exact (finStep_lt (hb i) hm _).le.trans (le_of_not_gt hv)

theorem terminal_actual_cut (h : OnSupport (horizontalRow k 0) C τ)
    (ht : τ < μ) (hn : τ ∉ range (horizontalRow k 0))
    (hk : ∀ j, ℵ₀ ≤ k j) (hg : StrictMono k)
    (hc : ContinuousBelow k) (he : ∀ ξ < μ, ∃ j, ξ < k j) :
    ∃ i ∈ StrictLimitPoints C, ∃ U, CutLaw C i U ∧
      HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) := by
  rcases h.first_cut ht (fun j => rowArray_regular hk (j,0))
      (fun j => (base_lt_horizontalRow k 0 j).le) hg.monotone hc he with
      ⟨i,_,hi⟩|⟨i,hi,_,⟨U,hu,hs,hτ⟩,hmin⟩
  · exact (hn ⟨i,hi⟩).elim
  have hE := (hu.small_or_compl_small _).resolve_left hs
  refine ⟨i,hi,U,⟨hu,hE,?_⟩,hτ⟩
  intro j hj
  apply (hu.eventually_or_eventually_not (fun t => j < t)).resolve_right
  intro h'
  exact hmin j hj ⟨U,hu,fun hno => (hu.small_iff_not_eventually _).mp hno
    (U.eventually_mono (U.eventually_and hE h') fun _ p => ⟨p.1.1,le_of_not_gt p.2⟩),hτ⟩

end InfinitaryCombinatorics.PCF
