import InfinitaryCombinatorics.MAD.RandomRequirements
import InfinitaryCombinatorics.MAD.Katetov

/-!
# A continuum recursion guarded by the Miller trace

Every old member has small image for the *same* node assignment.
At a requirement already met one may reuse an earlier member: the
proof does not infer that every proper ideal can absorb the family.
-/

namespace InfinitaryCombinatorics.Forcing.Random.MillerSeparation

open Set MeasureTheory Cardinal SetIdeal Invariants Invariants.Cichon Filter Topology
open scoped ENNReal NNReal
noncomputable section


open MADTheory
variable {A : Set (Set ℕ)}

def guard (f : ℕ → List ℕ) (a _ : Set ℕ) : Prop :=
  MadMiller.trace.Small (· ∈ f '' a)

theorem guarded {f : ℕ → List ℕ} (ha : A.Infinite) (g : A.Pairwise (guard f)) :
    ∀ a ∈ A, MadMiller.trace.Small (· ∈ f '' a) := by
  intro a am
  obtain ⟨b,bm,diff⟩ := (ha.diff (finite_singleton a)).nonempty
  exact g am bm (Ne.symm (show b ≠ a from diff))

/-- Extend any small infinite seed which already respects the chosen assignment. -/
theorem construct (add : additivity nullIdeal = 𝔠) (f : ℕ → List ℕ)
    (ha : R0.AlmostDisjoint A) (small : #A < 𝔠)
    (seed : ∀ a ∈ A, MadMiller.trace.Small (· ∈ f '' a)) :
    ∃ D, A ⊆ D ∧ MAD D ∧ catches D ∧
      ∀ a ∈ D, MadMiller.trace.Small (· ∈ f '' a) := by
  classical
  haveI : Nonempty Task := ⟨fun _ => ⟨∅,MeasurableSet.empty⟩⟩
  let P (t : Task) (D : Set (Set ℕ)) :=
    (misses (fun i => (t i).val)).IsProper → ∃ a ∈ D, Positive (misses (fun i => (t i).val)) a
  have step (t : Task) (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B)
      (g : B.Pairwise (guard f)) (hc : #B < 𝔠) :
      ∃ b, (ADFamily (insert b B) ∧ (insert b B).Pairwise (guard f)) ∧
        ∀ D, insert b B ⊆ D → P t D := by
    by_cases done : P t B
    · obtain ⟨b,bm⟩ := hb.1.nonempty
      refine ⟨b,by rw [insert_eq_of_mem bm]; exact ⟨hb.2,g⟩,fun D sub hp => ?_⟩
      obtain ⟨a,am,h⟩ := done hp
      exact ⟨a,sub (mem_insert_of_mem _ am),h⟩
    let E : Events := fun i => (t i).val
    have proper : (misses E).IsProper := Classical.byContradiction
      fun bad => done (fun good => (bad good).elim)
    have old (a) (am : a ∈ B) : (misses E).Small (· ∈ a) :=
      Classical.byContradiction fun bad => done (fun _ => ⟨a,am,bad⟩)
    obtain ⟨b,hi,orth,hit,ok⟩ := escape (fun i => (t i).property) proper
      (hc.trans_eq add.symm) old f
    refine ⟨b,⟨ad_insert_orthogonal hb.2 hi orth,?_⟩,fun D sub _ => ⟨b,sub (mem_insert _ _),hit⟩⟩
    intro a am _ _ _
    rcases mem_insert_iff.mp am with rfl | h
    · exact ok
    · exact guarded hb.1 g _ h
  obtain ⟨D,sub,hd,g,h⟩ := run_ad_pair task_size P ha small (guard f)
    (fun _ ha _ _ _ => seed _ ha) step
  have hit : catches D := fun E meas hp => h (fun i => ⟨E i,meas i⟩) hp
  exact ⟨D,sub,hit.maximal hd,hit,guarded hd.1 g⟩

end
end InfinitaryCombinatorics.Forcing.Random.MillerSeparation
