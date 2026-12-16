import InfinitaryCombinatorics.PCF.GuardedUltras

/-!
# Reading an absolute PCF threshold with only local progressivity
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X : Type u} {J L K U : Ideal X}
  {a b : X → Cardinal.{u}} {τ μ : Cardinal.{u}}

/-- The forward implication uses a generator on a progressive copy;
its intersection with the agreement locus works for the actual table
against *all* ultrafilters, not just those extending the given guard. -/
theorem threshold_le_iff (ha : ∀ x, (a x).IsRegular)
    (hu : U.IsUltrafilterDual) (hp : U.Eventually fun x => #X < a x)
    (ht : HasTrueCofinality (frame a U) (length μ)) :
    (belowIdeal a τ).Le U ↔ τ ≤ μ := by
  classical
  refine ⟨?_,positive_threshold a hu ht⟩
  intro hl
  by_contra! hμ
  obtain ⟨x,hx⟩ : ∃ x, #X < a x := by
    by_contra! hh
    exact hu.1.not_eventually_false (U.eventually_mono hp fun x hy => hy.not_ge (hh x))
  let b (z : X) := if #X < a z then a z else a x
  have hb (z) : (b z).IsRegular := by
    unfold b
    split
    · exact ha _
    exact ha _
  have hpb (z) : #X < b z := by
    unfold b
    split
    · assumption
    exact hx
  have he : U.Eventually fun z => a z = b z :=
    U.eventually_mono hp fun _ hz => (if_pos hz).symm
  have ht' := tcf_of_eventual_eq ha hb hu.1 (true_length_regular ha hu.1 ht) he ht
  obtain ⟨B,hB⟩ := jech_9_5 hb hpb
  have hB' : U.Eventually (B μ) := ((hB.readout_iff hb hpb hpb hu.1 id).mp ht').1
  let S (z) := a z = b z ∧ z ∈ B μ
  have hs : (belowIdeal a τ).Small S := by
    intro V hv hv'
    have hS : V.Eventually S :=
      not_not.mp fun hn => hv' ((hv.small_iff_not_eventually S).mpr hn)
    obtain ⟨ν,hν,hval⟩ := ultra_tcf_indexed hb hv
    have hn : ¬ V.Small (B μ) :=
      fun h => (hv.small_iff_not_eventually _).mp h (V.eventually_mono hS fun _ hz => hz.2)
    have hm := (cofBelow_iff b hval _).mp ((hB.generates μ).small V hv hn)
    have hval' := tcf_of_eventual_eq hb ha hv.1 hν
      (V.eventually_mono hS fun _ hz => hz.1.symm) hval
    exact (cofBelow_iff a hval' _).mpr (hm.trans_le (Order.succ_le_of_lt hμ))
  exact (hu.small_iff_not_eventually S).mp (hl S hs) (U.eventually_and he hB')

end InfinitaryCombinatorics.PCF
