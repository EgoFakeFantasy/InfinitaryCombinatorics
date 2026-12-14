import InfinitaryCombinatorics.Forcing.RandomReal
import Mathlib.Probability.Independence.InfinitePi

/-! A Boolean subset name in the random product has a measurable
reading independent of every coordinate outside a countable set. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon
open scoped ENNReal

variable {I : Type}

theorem countable_support {Ω : Type} {m : I → MeasurableSpace Ω} {s : Set Ω}
    (h : MeasurableSet[⨆ i, m i] s) :
    ∃ S : Set I, S.Countable ∧ ∀ i ∉ S, MeasurableSet[⨆ j ∈ ({i} : Set I)ᶜ, m j] s := by
  rw [measurableSet_iSup] at h
  induction h with
  | basic u hu =>
    obtain ⟨j,hj⟩ := hu
    refine ⟨{j},countable_singleton _,fun i ne => ?_⟩
    have out : j ∈ ({i} : Set I)ᶜ := fun e => ne (Eq.symm e)
    exact (show m j ≤ ⨆ k ∈ ({i} : Set I)ᶜ, m k from
      le_iSup_of_le j (le_iSup_of_le out le_rfl)) u hj
  | empty =>
    refine ⟨∅,countable_empty,fun i _ => ?_⟩
    letI := ⨆ j ∈ ({i} : Set I)ᶜ, m j
    exact MeasurableSet.empty
  | compl _ _ ih =>
    obtain ⟨S,c,hS⟩ := ih
    exact ⟨S,c,fun i hi => (hS i hi).compl⟩
  | iUnion f _ ih =>
    choose S c hS using ih
    exact ⟨⋃ n, S n,countable_iUnion c,fun i hi => MeasurableSet.iUnion fun n =>
      hS n i (fun e => hi (mem_iUnion.mpr ⟨n,e⟩))⟩

abbrev Sample (I : Type) := I → ℕ → Bool
noncomputable def prob (I : Type) : Measure (Sample I) := Measure.infinitePi fun _ => law

instance (I : Type) : IsProbabilityMeasure (prob I) := by unfold prob; infer_instance

abbrev Algebra (I : Type) := Completion (Poset (prob I))

abbrev coord (i : I) := MeasurableSpace.comap (fun x : Sample I => x i) inferInstance

theorem fresh_indep {f : Sample I → ℕ → Bool} {i : I}
    (hf : Measurable[⨆ j ∈ ({i} : Set I)ᶜ, coord j] f) :
    IndepFun f (fun x => x i) (prob I) := by
  have ind : iIndep (coord (I := I)) (prob I) :=
    iIndepFun_infinitePi (P := fun _ : I => law) (X := fun _ => id) (fun _ => measurable_id)
  have h := indep_iSup_of_disjoint (m := coord)
    (fun j : I => (show Measurable (fun x : Sample I => x j) from
      measurable_pi_apply j).comap_le) ind (disjoint_compl_left (a := ({i} : Set I)))
  exact indep_of_indep_of_le h hf.comap_le
    (show coord i ≤ ⨆ j ∈ ({i} : Set I), coord j from
      le_iSup_of_le i (le_iSup_of_le (mem_singleton _) le_rfl))

theorem read (v : ℕ → Algebra I) :
    ∃ f : Sample I → ℕ → Bool, Measurable f ∧
      (∀ n, value (prob I) {x | f x n = true} = v n) ∧
      ∃ S : Set I, S.Countable ∧ ∀ i ∉ S, IndepFun f (fun x => x i) (prob I) := by
  classical
  choose a ma eq using fun n => representative (v n)
  choose S c off using fun n => countable_support (m := coord) (ma n)
  let f (x : Sample I) (n : ℕ) := if x ∈ a n then true else false
  have measurable_f (m : MeasurableSpace (Sample I)) (hm : ∀ n, MeasurableSet[m] (a n)) :
      Measurable[m] f :=
    measurable_pi_lambda _ fun n => Measurable.ite (p := fun x => x ∈ a n)
      (hm n) measurable_const measurable_const
  refine ⟨f,measurable_f _ ma,fun n => ?_,⋃ n, S n,countable_iUnion c,fun i hi =>
    fresh_indep (measurable_f _ fun n => off n i (fun e => hi (mem_iUnion.mpr ⟨n,e⟩)))⟩
  simpa [f] using eq n

end Random.Product

end InfinitaryCombinatorics.Forcing
