import InfinitaryCombinatorics.PCF.TerminalForward

/-!
# No preceding ω-block reaches a stable illegal cut

If one did, the terminal row would be eventually constant there.
This point matters even when the terminal values at distinct sites
have repetitions.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem omegaStep_monotone : Monotone (omegaStep : Cardinal.{u} → Cardinal.{u}) := by
  intro α β h
  exact ciSup_le fun n => ((finStep_strictMono_base n).monotone h).trans
    (finStep_lt_omegaStep β n).le

theorem StableTerminal.gap (h : StableTerminal k Y q τ)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hs : (k q).IsSingular)
    (hn : τ ∉ range (horizontalRow k 0)) : ∀ j < q, omegaStep (k j) < k q := by
  obtain ⟨hy,_,hi,hp,ht,_⟩ := h
  intro j hj
  apply lt_of_le_of_ne (omegaStep_le (hg hj) hs)
  intro he
  have h0 (l) := (hu.trans (hk l)).le
  let a := horizontalRow k 0
  have hr (l) : (a l).IsRegular := rowArray_regular h0 (l,0)
  have hco : HasTrueCofinality (frame (fun _ => a j) (cutWindow Y q hi)) (length (a j)) :=
    constant_tcf (hr j) (((mk_ord_toType δ).trans_lt (hk j)).trans
      (base_lt_horizontalRow k 0 j)) hp
  have heq : (cutWindow Y q hi).Eventually fun l => a j = a l := by
    refine ⟨j,hj,fun l hl hjl hne => hne ?_⟩
    change Order.succ (omegaStep (k j)) = Order.succ (omegaStep (k l))
    exact congrArg Order.succ (le_antisymm (omegaStep_monotone (hg hjl).le)
      ((omegaStep_le (hg (hy hl)) hs).trans_eq he.symm))
  exact hn ⟨j,unique_tcf a
    (tcf_of_eventual_eq (fun _ => hr j) hr hp (hr j) heq hco) ht⟩

theorem StableTerminal.iterate (h : StableTerminal k Y q τ)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hs : (k q).IsSingular) (hn : τ ∉ range (horizontalRow k 0)) (hi : i < q)
    (n : ℕ) : omegaStep^[n] (k i) < k q := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ Y) h.2.1)
  induction n with
  | zero => exact hg hi
  | succ n ih =>
    obtain ⟨j,hj,hlt⟩ := hc q hl _ ih
    rw [Function.iterate_succ_apply']
    exact (omegaStep_monotone hlt.le).trans_lt (h.gap hu hk hg hs hn j hj)


end InfinitaryCombinatorics.PCF
