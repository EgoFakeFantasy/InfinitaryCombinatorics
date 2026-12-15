import InfinitaryCombinatorics.PCF.ForwardValue

/-!
# Prune on the actual rightmost terminal cut

If no original large set isolates the value, the later support
is made of actual terminal cofinalities from the first cut.
The name and the realizing law are not interchangeable.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem TailKernel.advance
    (h : TailKernel (horizontalRow k 0) C X i U τ B)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit q) (hs : (k q).IsSingular) (hlt : i < q)
    (hr : RightmostCut (horizontalRow k 0) (tailImage (horizontalRow k 0) X i) τ q) :
    ∃ Y ⊆ tailImage (horizontalRow k 0) X i ∩ Ioo i q, StableTerminal k Y q τ := by
  let a := horizontalRow k 0
  let T := tailImage a X i
  let P := pruneSites B (T ∩ Ici q) (Order.succ (k q)) τ a
  let Y := (T ∩ Ioo i q) ∩ P
  have hy : q ∈ StrictLimitPoints Y := by
    refine ⟨⟨i,hlt⟩,?_⟩
    intro j hj
    obtain ⟨V,hv,hv',ht⟩ := hr.active (max i j) (max_lt hlt hj)
    have hp : V.Eventually P := h.system.prune h.regular h.prog hv ht
      (inter_subset_left.trans h.sub_top) hr.inactive _
    have he := (hv.small_or_compl_small _).resolve_left hv'
    by_contra hn
    apply hv.1.not_eventually_false
    refine V.eventually_mono (V.eventually_and he hp) (fun t hx => ?_)
    have hu := max_lt_iff.mp (show max i j < t from hx.1.2)
    exact hn ⟨t,⟨⟨hx.1.1.1,hu.1,hx.1.1.2⟩,hx.2⟩,hu.2,hx.1.1.2⟩
  refine ⟨Y,inter_subset_left,StableTerminal.make h.regular h.prog
    (fun _ hj => hj.1.2.2) hy ?_⟩
  intro V hv
  apply h.on_pruned hc hg hi hs hv _ inter_subset_right
  intro ν hν
  have ha : AtTail a Y q ν := ⟨V,hv,hν⟩
  exact (ha.onSupport.mono (show Y ⊆ T from fun _ hj => hj.1.1)).tailImage_lift
    h.regular h.prog

structure ForwardRealization (k : Point δ → Cardinal.{u}) (C : Set (Point δ))
    (i q : Point δ) (τ : Cardinal.{u}) (Y : Set (Point δ)) : Prop where
  further : i < q
  singular : (k q).IsSingular
  scale : StableTerminal k Y q τ
  between : Y ⊆ Ioo i q
  terms : ∀ j ∈ Y, horizontalRow k 0 j < τ ∧ AtTail (horizontalRow k 0) C i
    (horizontalRow k 0 j)
  returns : ∀ ρ, OnSupport (horizontalRow k 0) Y ρ →
    ρ ≤ τ ∧ AtTail (horizontalRow k 0) C i ρ ∧ (ρ < τ → ρ ∈ range (horizontalRow k 0))
  rightmost : ¬ OnSupport (horizontalRow k 0) (tailImage (horizontalRow k 0) C i ∩ Ici q) τ


end InfinitaryCombinatorics.PCF
