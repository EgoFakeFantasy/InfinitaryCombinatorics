import InfinitaryCombinatorics.PCF.IdealProduct
import Mathlib.Data.Set.Countable
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Choose
import Mathlib.Order.Monotone.Basic

/-!
# Copying countably many tests on one increasing sequence

The sequence need not have large range for the original ultrafilter.
Every individual test, instead, is eventually true modulo finite.
-/

namespace InfinitaryCombinatorics.PCF
open Set PcfProject
universe u v
variable {I : Type u} [LinearOrder I] [WellFoundedLT I]
  {U : Ideal I} {E : Set I}

/-- A free ultrafilter on a well-order is concentrated on points
whose strict final segments are large. -/
theorem large_strict_tails (hu : U.IsUltrafilterDual)
    (hne : ∀ i, U ≠ Ideal.excludePoint i) :
    U.Eventually fun i => U.Eventually fun j => i < j := by
  classical
  let A := {i | ¬ U.Eventually fun j => i < j}
  by_cases h : A.Nonempty
  · obtain ⟨i,hi,hmin⟩ := wellFounded_lt.has_min A h
    have hs := (hu.small_or_compl_small (fun j => i < j)).resolve_right hi
    apply U.subset_small (U.union_small hs (hu.singleton_small_of_ne_excludePoint (hne i)))
    intro j hj
    exact (le_of_not_gt (hmin j hj)).lt_or_eq.imp_right Eq.symm
  exact U.eventually_of_forall fun i => Classical.byContradiction fun hi => h ⟨i,hi⟩

/-- Simultaneous trace for a prescribed set and any countable
collection of large predicates. No selectivity is required. -/
theorem increasing_trace {X : Type v} [Countable X]
    (hu : U.IsUltrafilterDual) (hne : ∀ i, U ≠ Ideal.excludePoint i)
    (hE : U.Eventually E) (P : X → I → Prop) (hP : ∀ x, U.Eventually (P x)) :
    ∃ e : ℕ → I, StrictMono e ∧ (∀ m, e m ∈ E) ∧
      ∀ x, ((Ideal.finiteSet ℕ).pushforward e).Eventually (P x) := by
  classical
  let T := {i ∈ E | U.Eventually fun j => i < j}
  have hT : U.Eventually T := U.eventually_and hE (large_strict_tails hu hne)
  obtain ⟨r,hr⟩ := exists_surjective_nat (Option X)
  let Q (n : ℕ) : I → Prop := (r n).elim (fun _ => True) P
  have hQ (n) : U.Eventually (Q n) := by
    unfold Q
    cases r n with
    | none => exact U.eventually_of_forall fun _ => trivial
    | some x => exact hP x
  have hA (n : ℕ) : U.Eventually fun i => ∀ j ≤ n, Q j i := by
    induction n with
    | zero => exact U.eventually_mono (hQ 0) fun i hi j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ hi
    | succ n ih =>
      apply U.eventually_mono (U.eventually_and ih (hQ (n+1)))
      intro i h j hj
      obtain hj|rfl := Nat.lt_or_eq_of_le hj
      · exact h.1 _ (Nat.le_of_lt_succ hj)
      exact h.2
  have get (i : T) (n : ℕ) : ∃ j : T, i.val < j.val ∧ ∀ m ≤ n, Q m j.val := by
    by_contra hn
    apply hu.1.not_eventually_of_forall_not _ (U.eventually_and hT
      (U.eventually_and i.property.2 (hA n)))
    exact fun j hj => hn ⟨⟨j,hj.1⟩,hj.2⟩
  choose z hz ha using get
  have ht : T.Nonempty := by
    by_contra hn
    exact hu.1.not_eventually_of_forall_not (fun i hi => hn ⟨i,hi⟩) hT
  let d : ℕ → T := Nat.rec (z ⟨ht.some,ht.some_mem⟩ 0) (fun n i => z i (n+1))
  refine ⟨fun m => (d m).val,strictMono_nat_of_lt_succ (fun n => hz (d n) (n+1)),
    fun m => (d m).property.1,fun x => ?_⟩
  obtain ⟨m,hm⟩ := hr (some x)
  change (Ideal.finiteSet ℕ).Small (fun n => ¬ P x (d n).val)
  apply (finite_lt_nat m).subset
  intro n hn
  change n < m
  apply lt_of_not_ge
  intro hmn
  have hall (p) : ∀ j ≤ p, Q j (d p).val := by
    cases p with
    | zero => exact ha _ _
    | succ p => exact ha _ _
  have H := hall n m hmn
  unfold Q at H
  rw [hm] at H
  exact hn H

end InfinitaryCombinatorics.PCF
