import InfinitaryCombinatorics.PCF.FirstBlockProfile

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
