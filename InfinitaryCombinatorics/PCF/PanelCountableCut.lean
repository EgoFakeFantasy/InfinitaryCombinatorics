import InfinitaryCombinatorics.PCF.PanelMapProjection

/-!
# A terminal law concentrated on a countable list has a countable cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
theorem CutLaw.countable_trace (h : CutLaw C i U) (hS : Y.Countable)
    (hy : U.Eventually Y) : Order.cof (Iio i) = ℵ₀ := by
  have hx := h.accumulates h.strict_limit.1 hy
  letI : Nonempty (Iio i) := ⟨⟨hx.1.choose,hx.1.choose_spec⟩⟩
  letI : NoMaxOrder (Iio i) := ⟨fun y => by
    obtain ⟨z,_,hy',hz⟩ := hx.2 _ y.property
    exact ⟨⟨z,hz⟩,hy'⟩⟩
  have hc : IsCofinal {s : Iio i | s.val ∈ Y} := by
    intro y
    obtain ⟨z,hz,hy',hz'⟩ := hx.2 _ y.property
    exact ⟨⟨z,hz'⟩,hz,hy'.le⟩
  have ha : {s : Iio i | s.val ∈ Y}.Countable :=
    hS.preimage Subtype.val_injective
  exact le_antisymm ((Order.cof_le hc).trans (le_aleph0_iff_set_countable.mpr ha))
    Order.aleph0_le_cof

theorem CutLaw.terminal_gap (h : CutLaw C l U)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hs : (k l).IsSingular)
    (ht : TerminalDefect k μ U τ) (hj : j < l) : omegaStep (k j) < k l := by
  refine lt_of_le_of_ne (omegaStep_le (hg hj) hs) fun he => ?_
  let a := horizontalRow k 0
  have hr (x) : (a x).IsRegular := rowArray_regular (fun t => (hu.trans (hk t)).le) (x,0)
  have hconst : HasTrueCofinality (frame (fun _ => a j) U) (length (a j)) :=
    constant_tcf (hr j) (((mk_ord_toType δ).trans_lt (hk j)).trans
      (base_lt_horizontalRow k 0 j)) h.ultra.1
  have heq : U.Eventually fun t => a j = a t := by
    apply U.eventually_mono (U.eventually_and (h.finalSeg _ hj) h.sites)
    rintro t ⟨hjt,_,htl⟩
    exact congrArg Order.succ (le_antisymm (omegaStep_monotone (hg hjt).le)
      ((omegaStep_le (hg htl) hs).trans_eq he.symm))
  exact ht.missing ⟨j,unique_tcf a
    (tcf_of_eventual_eq (fun _ => hr j) hr h.ultra.1 (hr j) heq hconst) ht.value⟩

theorem CutLaw.terminal_bands (h : CutLaw C l U)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k)
    (hg : StrictMono k) (hs : (k l).IsSingular) (ht : TerminalDefect k μ U τ)
    (hi : i < l) (m : ℕ) : omegaStep^[m] (k i) < k l := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) h.strict_limit)
  induction m with
  | zero => exact hg hi
  | succ m ih =>
    obtain ⟨j,hj,hlt⟩ := hc l hl _ ih
    rw [Function.iterate_succ_apply']
    exact (omegaStep_monotone hlt.le).trans_lt (h.terminal_gap hu hk hg hs ht hj)

end InfinitaryCombinatorics.PCF
