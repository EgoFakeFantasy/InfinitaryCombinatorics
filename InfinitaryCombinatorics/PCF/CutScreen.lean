import InfinitaryCombinatorics.PCF.FiniteBlockScreens

/-!
# One screen for terminal sites and variable finite heights

The same test works for every tail law; its evaluation depends on
the label and on the original site, but not on the law. The
realized label of a failing graph is not assumed below the cap.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {K U V : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {g : Point δ → ℕ}

theorem CutLaw.screen_iff (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hw : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hτ : τ.IsRegular)
    (hn : Order.succ (omegaStep (k i)) ≠ τ)
    (hm : τ ≤ omegaStep (omegaStep (k i)))
    (f : Point δ → ℕ) :
    (U.Eventually fun j => LabelScreen B (k i) τ (j,f j)) ↔
    HasTrueCofinality (frame (fun j => rowArray k (j,f j)) U) (length τ) := by
  let z (j : Point δ) := (j,f j)
  let a := rowArray k ∘ z
  have hb (j) : k j < a j := by
    unfold a Function.comp z
    cases f j with
    | zero => exact (lt_omegaStep _).trans (Order.lt_succ _)
    | succ n => exact lt_finStep_succ _ n
  have hp' (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨j,_|n⟩
    · exact (hp j).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp j).trans (lt_finStep_succ _ n)
  have read := readout_tcf_iff z (rowArray_regular hk) hp' h.ultra
  constructor
  · intro he
    obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (a := a)
      (fun j => rowArray_regular hk (z j)) h.ultra
    have hlo := h.lower hc hg hi hs (fun j => rowArray_regular hk (z j)) hb ht
    have hs' := (read ν).mpr ht
    have hv := h.ultra.pushforward z
    have hle : ν ≤ τ := hB.tcf_le_of_mem hv hs' (U.eventually_mono he fun _ hj => hj.1)
    have hne : ¬ ν < τ := by
      intro hl
      apply ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
        (hB.generates _) hv hs'
      exact U.subset_small he fun _ hx h' => (h'.2 ν hlo hl) hx
    exact (le_antisymm hle (le_of_not_gt hne)) ▸ ht
  intro ht
  have ht' := (read τ).mpr ht
  have hv := h.ultra.pushforward z
  refine hB.double_screen (x := z) hk hp hw hτ hn hm ?_ ?_
  · exact (h.ultra.small_or_compl_small (z ⁻¹' B τ)).resolve_left
      (ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
        (hB.generates _) hv ht')
  intro ν hl
  exact (h.ultra.eventually_or_eventually_not (fun j => z j ∈ B ν)).resolve_left
    fun he => hl.not_ge (hB.tcf_le_of_mem hv ht' he)

end InfinitaryCombinatorics.PCF
