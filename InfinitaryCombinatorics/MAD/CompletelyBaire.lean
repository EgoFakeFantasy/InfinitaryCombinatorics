import InfinitaryCombinatorics.MAD.ClosedCrowded
import InfinitaryCombinatorics.MAD.SupportClosedCopy

/-!
# Complete Baireness and countable closed sets

In a second countable metrizable space the absence of a nonempty
countable closed set without isolated points characterizes complete
Baireness. The reverse implication uses a dense sequence that eventually
belongs to each prescribed dense open set.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants TopologicalSpace

namespace ScatteredCountableClosed

/-- Choose a point in the nth basic open set meeting the first n tests. -/
private theorem dense_sequence {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (x₀ : X) (G : ℕ → Set X) (ho : ∀ n, IsOpen (G n)) (hd : ∀ n, Dense (G n)) :
    ∃ p : ℕ → X, Dense (range p) ∧ ∀ n i, i < n → p n ∈ G i := by
  have hit (n : ℕ) (V : Set X) (op : IsOpen V) (ne : V.Nonempty) :
      ∃ x ∈ V, ∀ i < n, x ∈ G i := by
    induction n generalizing V with
    | zero => exact ⟨ne.some,ne.some_mem,fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ n ih =>
      obtain ⟨x,hx,good⟩ := ih (V ∩ G n) (op.inter (ho n)) ((hd n).inter_open_nonempty V op ne)
      refine ⟨x,hx.1,fun i hi => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact good i lt
      exact hx.2
  obtain ⟨B,count,noempty,basis⟩ := exists_countable_basis X
  obtain ⟨V,hV,_,_⟩ := basis.exists_subset_of_mem_open (mem_univ x₀) isOpen_univ
  obtain ⟨u,eq⟩ := count.exists_eq_range ⟨V,hV⟩
  have mem (n : ℕ) : u n ∈ B := by rw [eq]; exact mem_range_self n
  have ne (n : ℕ) : (u n).Nonempty :=
    ne_empty_iff_nonempty.mp fun e => noempty (e ▸ mem n)
  choose p hp good using fun n => hit n (u n) (basis.isOpen (mem n)) (ne n)
  refine ⟨p,dense_iff_inter_open.mpr ?_,good⟩
  rintro W hw ⟨x,hx⟩
  obtain ⟨A,ha,_,sub⟩ := basis.exists_subset_of_mem_open hx hw
  rw [eq] at ha
  obtain ⟨n,rfl⟩ := ha
  exact ⟨p n,sub (hp n),mem_range_self n⟩

variable {X : Type} [TopologicalSpace X] [MetrizableSpace X] [SecondCountableTopology X]

/-- If the intersection misses U, the dense sequence inside U has no
isolated point. Each closed complement of U ∩ G n meets that sequence
only among its first n + 1 terms. -/
theorem baire (h : ScatteredCountableClosed X) : BaireSpace X := by
  constructor
  intro G ho hd
  apply dense_iff_inter_open.mpr
  intro U hu ne
  by_contra miss
  obtain ⟨p,dense,tail⟩ := dense_sequence ne.some G ho hd
  let C (n : ℕ) := (U ∩ G n)ᶜ
  have cover (x : X) : ∃ n, x ∈ C n := by
    by_contra none
    have all (n : ℕ) : x ∈ U ∩ G n := Classical.byContradiction fun out => none ⟨n,out⟩
    exact miss ⟨x,(all 0).1,mem_iInter.mpr fun n => (all n).2⟩
  have perf : Preperfect (U ∩ range p) := by
    rw [preperfect_iff_nhds]
    intro x hx V hv
    obtain ⟨n,hn⟩ := cover x
    obtain ⟨W,sub,op,hxw⟩ := mem_nhds_iff.mp hv
    have hit := (hd n).inter_open_nonempty (W ∩ U) (op.inter hu) ⟨x,hxw,hx.1⟩
    obtain ⟨y,⟨⟨hyw,hyu⟩,hyg⟩,hyp⟩ := dense.inter_open_nonempty _
      ((op.inter hu).inter (ho n)) hit
    refine ⟨y,⟨sub hyw,hyu,hyp⟩,?_⟩
    rintro rfl
    exact hn ⟨hyu,hyg⟩
  have trace (n : ℕ) : ((U ∩ range p) ∩ C n).Finite := by
    apply ((finite_Iic n).image p).subset
    rintro _ ⟨⟨hu',⟨i,rfl⟩⟩,out⟩
    exact ⟨i,le_of_not_gt fun lt => out ⟨hu',tail i n lt⟩,rfl⟩
  have reg (n : ℕ) : IsFσSet (C n) :=
    ⟨fun _ => C n,fun _ => (hu.inter (ho n)).isClosed_compl,(iUnion_const (ι := ℕ) (C n)).symm⟩
  have size : #ℕ < dominatingNumber := by
    rw [mk_nat]
    exact aleph0_lt_boundingNumber.trans_le bounding_le_dominating
  obtain ⟨D,_,closedD,count,nonempty,crowded⟩ := exists_closed_crowded_of_small_cover
    (dense.inter_open_nonempty U hu ne) perf C size cover reg trace
  exact h D closedD count nonempty crowded

/-- In a second countable metrizable space, it suffices to test the
countable closed subspaces for isolated points. -/
theorem iff_closed_baire :
    ScatteredCountableClosed X ↔ ∀ D : Set X, IsClosed D → BaireSpace D :=
  ⟨fun h _ hd => (h.closed hd).baire,of_closed_baire⟩

end ScatteredCountableClosed
end InfinitaryCombinatorics.MADTheory
