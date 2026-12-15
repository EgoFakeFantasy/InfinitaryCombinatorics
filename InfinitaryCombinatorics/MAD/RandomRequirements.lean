import InfinitaryCombinatorics.MAD.RandomEscape
import InfinitaryCombinatorics.Forcing.RandomNoP
import InfinitaryCombinatorics.Forcing.RandomReal
import InfinitaryCombinatorics.MAD.Bookkeeping

/-!
# Random preservation as a family of continuum many requirements

We only enumerate actual measurable event sequences for the ground
random law. No cardinality bound on arbitrary ideals is needed.
A constant event on each member of a prescribed infinite set checks
ordinary maximality.
-/

namespace InfinitaryCombinatorics.Forcing.Random.MillerSeparation

open Set MeasureTheory Cardinal SetIdeal Invariants Invariants.Cichon Filter Topology
open scoped ENNReal NNReal
noncomputable section


open MADTheory

def catches (A : Set (Set ℕ)) : Prop :=
  ∀ E : Events, (∀ i, MeasurableSet (E i)) → (misses E).IsProper →
    ∃ a ∈ A, Positive (misses E) a

abbrev Task := ℕ → {U : Set (ℕ → Bool) // MeasurableSet U}

open MeasurableSpace in
theorem task_size : #Task ≤ 𝔠 := by
  let X := ℕ → Bool
  have h := cardinal_measurableSet_le_continuum (s := range (natGeneratingSequence X))
    (mk_range_le.trans (mk_nat.le.trans aleph0_le_continuum))
  rw [generateFrom_natGeneratingSequence] at h
  unfold Task
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right h).trans_eq continuum_power_aleph0

variable {A : Set (Set ℕ)}

theorem catches.maximal (hit : catches A) (ha : R0.AlmostDisjoint A) : MAD A := by
  classical
  refine ⟨ha,fun s hi => ?_⟩
  let E : Events := fun i => if i ∈ s then Set.univ else ∅
  have meas (i) : MeasurableSet (E i) := by unfold E;split <;> simp
  have proper : (misses E).IsProper := by
    intro sm
    have eq : Hits.recur E Set.univ = Set.univ := by
      apply eq_univ_of_forall
      intro x
      refine mem_iInter.mpr fun n => ?_
      obtain ⟨i,h,g⟩ := hi.exists_gt n
      exact mem_iUnion₂.mpr ⟨i,⟨mem_univ _,not_lt_of_ge g.le⟩,by simp [E,h]⟩
    have eq' := (Hits.exh_iff law meas Set.univ).mp sm
    rw [eq,measure_univ] at eq'
    exact one_ne_zero eq'
  obtain ⟨a,ha',live⟩ := hit E meas proper
  refine ⟨a,ha',fun fin => live ((Hits.exh_iff law meas _).mpr ?_)⟩
  obtain ⟨m,hm⟩ := fin.bddAbove
  apply measure_mono_null (t := ∅) _ measure_empty
  intro x hx
  obtain ⟨i,hi,g⟩ := mem_iUnion₂.mp (mem_iInter.mp hx (m+1))
  have si : i ∈ s := by by_contra bad; simp [E,bad] at g
  have bound : i ≤ m := hm ⟨si,hi.1⟩
  exact (hi.2 (Nat.lt_succ_of_le bound)).elim

theorem catches.preserves (hit : catches A) (v : ℕ → Algebra) (p : Algebra)
    (inf : p ≤ infiniteValue v) (orth : ∀ a ∈ A, p ≤ finiteOn v a) : p = ⊥ := by
  by_contra nz
  obtain ⟨E,meas,adm,ext⟩ := hits_events (J := generatedIdeal A) nz inf
    (fun _ h => finiteOn_ideal h orth)
  obtain ⟨a,ha,big⟩ := hit E meas adm.1
  exact big (ext _ (inIdeal_of_mem ha))

end
end InfinitaryCombinatorics.Forcing.Random.MillerSeparation
