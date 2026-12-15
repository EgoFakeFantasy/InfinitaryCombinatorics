import InfinitaryCombinatorics.PCF.StableTerminal

/-!
# Value on the pruned cut

All earlier addresses have terminal label at most the immediate
successor of the cut. Purging just this one exceptional label
is necessary: the base singular can itself be an ω-limit.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem TailKernel.on_pruned
    (h : TailKernel (horizontalRow k 0) C X i U τ B)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit q) (hs : (k q).IsSingular)
    {V : Ideal (Point δ)} (hv : CutLaw Y q V)
    (hx : ∀ ρ, HasTrueCofinality (frame (horizontalRow k 0) V) (length ρ) →
      AtTail (horizontalRow k 0) X i ρ)
    (hy : Y ⊆ pruneSites B (tailImage (horizontalRow k 0) X i ∩ Ici q)
      (Order.succ (k q)) τ (horizontalRow k 0)) :
    HasTrueCofinality (frame (horizontalRow k 0) V) (length τ) := by
  obtain ⟨ρ,_,ht⟩ := ultra_tcf_indexed h.regular hv.ultra
  have hρ := hx _ ht
  rcases (h.status hρ).1.eq_or_lt with rfl|hlt
  · exact ht
  obtain ⟨x,hx'⟩ := (h.status hρ).2 hlt
  have hl := hv.lower hc hg hi hs h.regular (base_lt_horizontalRow k 0) ht
  have hp := pruneSites.excludes h.regular h.prog h.system hv.ultra
    (V.eventually_mono hv.sites (fun _ hm => hy hm.1)) ht hlt
  by_cases he : q ≤ x
  · have hmem : x ∈ tailImage (horizontalRow k 0) X i := by
      change AtTail (horizontalRow k 0) X i (horizontalRow k 0 x)
      rw [hx']
      exact hρ
    exact (hp.2 x ⟨hmem,he⟩ hx').elim
  apply (hp.1 _).elim
  apply le_antisymm _ (Order.succ_le_of_lt hl)
  rw [← hx']
  exact Order.succ_le_succ (omegaStep_le (hg (lt_of_not_ge he)) hs)

theorem TailKernel.isolate
    (h : TailKernel (horizontalRow k 0) C X i U τ B)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hl : ∃ j, j < i)
    (hn : ¬ OnSupport (horizontalRow k 0) (tailImage (horizontalRow k 0) X i ∩ Ici i) τ) :
    ∃ Y ⊆ X, U.Eventually Y ∧ StableTerminal k Y i τ := by
  let P := pruneSites B (tailImage (horizontalRow k 0) X i ∩ Ici i)
    (Order.succ (k i)) τ (horizontalRow k 0)
  have hp : U.Eventually P := h.system.prune h.regular h.prog h.law.ultra h.value
    (inter_subset_left.trans h.sub_top) hn _
  have hy := U.eventually_and h.large hp
  refine ⟨X ∩ P,inter_subset_left,hy,StableTerminal.make h.regular h.prog
    (inter_subset_left.trans (h.inside.trans inter_subset_right))
    (h.law.accumulates hl hy) ?_⟩
  intro V hv
  exact h.on_pruned hc hg hi hs hv (fun _ ht =>
    AtTail.mono ⟨V,hv,ht⟩ inter_subset_left) inter_subset_right


end InfinitaryCombinatorics.PCF
