import InfinitaryCombinatorics.Forcing.Master

/-! Predensity in the trace gives a single local countable cover
for every digit of a name. No ccc assumption on the forcing or
countability assumption on the alphabet is used. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {P X : Type} [Preorder P]

theorem Master.cover {q : P} {M : Set P} {E : Set (Set P)} (master : Master q M E)
    {D : Set P} (mem : D ∈ E) (dense : DenseInOrder D) :
    cone q ≤ ⨆ t ∈ D ∩ M, cone t := by
  have sub : cone q ≤ ⨆ t : ↥(D ∩ M), cone t.val := by
    refine cone_le_iSup_iff.mpr fun r rq => ?_
    obtain ⟨t,ht,s,sr,st⟩ := master D mem dense r rq
    exact ⟨s,sr,⟨t,ht⟩,cone_mono st⟩
  exact sub.trans (iSup_le fun t => le_iSup_of_le t.val (le_iSup_of_le t.property le_rfl))

theorem ProperOnClub.countable_cover (proper : ProperOnClub P)
    {v : ℕ → X → Completion P} (hv : PartitionName v) (p : P) :
    ∃ q ≤ p, ∃ S : Set X, S.Countable ∧ ∀ n, cone q ≤ event (v n) (· ∈ S) := by
  let D (n : ℕ) := {r : P | ∃ x, cone r ≤ v n x}
  have dense (n) : DenseInOrder (D n) := fun r =>
    cone_le_iSup_iff.mp (show cone r ≤ ⨆ x, v n x from le_top.trans (hv.1 n).ge) r le_rfl
  obtain ⟨C,club,get⟩ := proper
  obtain ⟨M,E,pm,de,c⟩ := club.2.1 {p} (countable_singleton _) (range D) (countable_range _)
  obtain ⟨q,qp,master⟩ := get M E c p (pm rfl)
  have cm := (club.1 M E c).1
  choose val l using fun n (t : ↥(D n ∩ M)) => t.property.1
  let S := ⋃ n, range (val n)
  refine ⟨q,qp,S,countable_iUnion fun n => ?_,fun n => ?_⟩
  · haveI : Countable ↥(D n ∩ M) := (cm.mono inter_subset_right).to_subtype
    exact countable_range _
  refine (master.cover (de (mem_range_self n)) (dense n)).trans
    (iSup_le fun t => iSup_le fun ht => ?_)
  exact (l n ⟨t,ht⟩).trans (le_iSup_of_le _ (le_iSup_of_le
    (mem_iUnion.mpr ⟨n,mem_range_self _⟩) le_rfl))

variable {v : ℕ → X → Completion P}

theorem ProperOnClub.no_collapse (proper : ProperOnClub P)
    (hv : PartitionName v) (big : ℵ₀ < #X) :
    (⨅ x, ⨆ i, v i x) = ⊥ := by
  refine cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ l
  obtain ⟨q,qp,S,c,h⟩ := proper.countable_cover hv p
  have all : Set.univ ⊆ S := by
    intro x _
    obtain ⟨i,nz⟩ := compatible_piece (v := fun i => v i x) (cone_pos q)
      ((cone_mono qp).trans (l.trans (iInf_le _ x)))
    exact event_of_compatible (T := (· ∈ S)) hv nz (h i)
  exact big.not_ge ((mk_univ (α := X)).ge.trans (le_aleph0_iff_set_countable.mpr (c.mono all)))

theorem ProperOnClub.no_countable_cofinal [Preorder X] (proper : ProperOnClub P)
    (hv : PartitionName v) (big : ℵ₀ < Order.cof X) :
    (⨅ x, ⨆ i, event (v i) (fun y => x ≤ y)) = ⊥ := by
  refine cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ l
  obtain ⟨q,qp,S,c,h⟩ := proper.countable_cover hv p
  have co : IsCofinal S := by
    intro x
    obtain ⟨i,nz⟩ := compatible_piece (v := fun i => event (v i) (fun y => x ≤ y))
      (cone_pos q) ((cone_mono qp).trans (l.trans (iInf_le _ x)))
    obtain ⟨a,ha⟩ := hv.possible nz i
    have mem := event_of_compatible (T := (· ∈ S)) hv ha (inf_le_left.trans (h i))
    exact ⟨a,mem,event_of_compatible (T := (x ≤ ·)) hv ha inf_le_right⟩
  exact big.not_ge ((Order.cof_le co).trans (le_aleph0_iff_set_countable.mpr c))

end InfinitaryCombinatorics.Forcing
