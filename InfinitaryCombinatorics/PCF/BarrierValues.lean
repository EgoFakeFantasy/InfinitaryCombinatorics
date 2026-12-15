import InfinitaryCombinatorics.PCF.BarrierLadder
import InfinitaryCombinatorics.PCF.MinimalPpTails

/-!
# Two directions at the finite endpoint

The heights decrease while the endpoint values can increase.
No monotonicity of true cofinality in the factors is used.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {κ ν : Cardinal.{u}} {k : I → Cardinal.{u}}
  {K U : Ideal I} {N m : ℕ} {g : I → ℕ}

variable {W : Ideal I} {b c : ℕ → Cardinal.{u}} {p : ℕ → I → ℕ}

/-- Actual values at the barriers and at their immediate successors,
over W and every further ultrafilter. -/
structure BarrierValues (k : I → Cardinal.{u}) (K W : Ideal I) (κ : Cardinal.{u})
    (m : ℕ) (p : ℕ → I → ℕ) (b c : ℕ → Cardinal.{u}) : Prop where
  window : FiniteWindow k K κ m
  proper : W.IsProper
  refines : K.Le W
  wall : ∀ n, UpperBarrier k K κ (m + 1 + n) (p n)
  here : ∀ n, HasTrueCofinality (frame (pairedRow k (p n)) W) (length (b n))
  after : ∀ n, HasTrueCofinality (frame (pairedRow k (fun i => p n i+1)) W) (length (c n))
  lifted : ∀ V : Ideal I, V.IsUltrafilterDual → W.Le V → ∀ n,
    HasTrueCofinality (frame (pairedRow k (p n)) V) (length (b n)) ∧
    HasTrueCofinality (frame (pairedRow k (fun i => p n i+1)) V) (length (c n))

theorem BarrierValues.labels (h : BarrierValues k K W κ m p b c) (n : ℕ) :
    (b n).IsRegular ∧ κ < c n ∧ c n ≤ finStep κ (m + 1 + n) ∧
      finStep κ (m + 1 + n) < b n := by
  obtain ⟨V,hv,hl⟩ := exists_ultrafilterDual_ideal_extending _ h.proper
  have hl' : K.Le V := fun S hs => hl _ (h.refines S hs)
  obtain ⟨hb,hc⟩ := h.lifted V hv hl n
  obtain ⟨ρ,hρ,ht⟩ := ultra_tcf_indexed (a := pairedRow k (p n))
    (fun j => finStep_regular (h.window.base j) _) hv
  have hr : (b n).IsRegular := unique_tcf _ ht hb ▸ hρ
  exact ⟨hr,h.window.lower _ hv hl' _ _ hc,(h.wall n).last _ hv hl' _
    (V.eventually_of_forall fun _ => Nat.lt_succ_self _) _ hc,
    (h.wall n).high _ hv hl' _ hb⟩

theorem BarrierValues.separated (h : BarrierValues k K W κ m p b c)
    {l n : ℕ} (hb : b l ≤ finStep κ (m+1+n)) :
    W.Eventually fun i => p n i < p l i := by
  apply heightSlab.descend
  intro V hv hl
  have hl' : K.Le V := fun S hs => hl _ (h.refines S hs)
  have ha := (h.lifted _ hv hl l).1
  have hd := (h.lifted _ hv hl n).1
  have hx := (h.wall n).high _ hv hl' _ hd
  have hn : ¬ V.Eventually (fun i => p l i < p n i) := by
    intro he
    exact ((h.labels l).2.2.2.trans_le (hb.trans hx.le)).not_ge
      ((h.wall l).last _ hv hl' _ he _ hd)
  apply (hv.eventually_or_eventually_not (fun i => p n i < p l i)).resolve_right
  intro h'
  have hz := (hv.eventually_or_eventually_not (fun i => p l i < p n i)).resolve_left hn
  have heq := V.eventually_mono (V.eventually_and hz h')
    (Q := fun i => pairedRow k (p l) i = pairedRow k (p n) i)
    (fun i hi => congrArg (fun z => finStep (k i) (z + 1))
      (le_antisymm (le_of_not_gt hi.2) (le_of_not_gt hi.1)))
  have hv' := tcf_of_eventual_eq (a := pairedRow k (p l)) (b := pairedRow k (p n))
    (fun j => finStep_regular (h.window.base j) _) (fun j => finStep_regular (h.window.base j) _)
    hv.1 (h.labels l).1 heq ha
  exact (hb.trans_lt hx).ne (unique_tcf _ hv' hd)

end InfinitaryCombinatorics.PCF
