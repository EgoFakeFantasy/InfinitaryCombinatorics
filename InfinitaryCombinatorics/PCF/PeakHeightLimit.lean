import InfinitaryCombinatorics.PCF.PeakRowEnvelope

/-!
# A second true height limit on the original finite addresses
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
theorem peakSite_small (hk : ∀ j, ℵ₀ ≤ k j) (y : Point δ × ℕ) :
    #(ULift.{u} ℕ) < rowArray k y := by
  simp only [mk_uLift,mk_nat,lift_aleph0]
  rcases y with ⟨j,_|n⟩
  · exact (hk j).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
  exact (hk j).trans_lt (lt_finStep_succ _ n)

/-- All free laws on the heights give the same terminal value as
the original row. This does not exchange two arbitrary ultrafilters. -/
theorem PeakReadings.height (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hf : FreeHeights L) :
    HasTrueCofinality (frame (peakValues k p x) L) (length τ) := by
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := peakValues k p x)
    (fun n => rowArray_regular hk (peakSites p x n)) hf.ultra
  have ht := (readout_tcf_iff (peakSites p x) (rowArray_regular hk)
    (peakSite_small hk) hf.ultra ν).mpr hv
  have hz := hf.ultra.pushforward (peakSites p x)
  have hle : ν ≤ τ := h.grid.system.tcf_le_of_mem hz ht
    ((Ideal.pushforward_eventually_iff _ _ _).mpr (L.eventually_mono (hf.tail 0)
      fun n _ => h.upper hk hp n))
  have he := ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
    (h.grid.system.generates _) hz ht
  have hc := (hz.small_or_compl_small _).resolve_left he
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  have hge : τ ≤ ν := terminal_le_of_mem hk hp h.grid.system hU.ultra (h.terminal U hU)
    (U.eventually_mono hU.sites fun _ hj => h.lower hk hp hw hf hc hj.1 hj.2)
  exact le_antisymm hle hge ▸ hv

/-- The conclusion is a genuine scale modulo the bounded height
ideal, on any preselected cofinal set of heights. -/
theorem PeakReadings.frechet (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hz : IsCofinal Z) :
    HasTrueCofinality (frame (peakValues k p x) (heightFr Z)) (length τ) := by
  apply tcf_of_all_extensions (fun n => rowArray_regular hk (peakSites p x n))
    (fun n => peakSite_small hk (peakSites p x n)) (heightFr_proper hz)
  exact fun _ hL he => h.height hk hp hw (freeHeights_of_extends hL he)

end InfinitaryCombinatorics.PCF
