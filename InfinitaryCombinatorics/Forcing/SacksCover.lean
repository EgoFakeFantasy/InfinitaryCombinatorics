import InfinitaryCombinatorics.Forcing.SacksReading
import InfinitaryCombinatorics.Forcing.Preservation

/-! A local countable cover suffices to prevent a new countable
cofinal sequence. The cover depends on a stronger condition. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Sacks
open Filter
variable {X : Type} {v : ℕ → X → Algebra}

theorem countable_cover (hv : PartitionName v) (p : Poset) :
    ∃ q ≤ p, ∃ S : Set X, S.Countable ∧ ∀ n, cone q ≤ event (v n) (· ∈ S) := by
  obtain ⟨q,qp,s,h⟩ := reading (h := Nat.succ) hv Nat.succ_pos
    (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id) p
  refine ⟨q,qp,⋃ n, (s.val n : Set X),countable_iUnion (fun n =>
    (s.val n).finite_toSet.countable),fun n => (h n).trans ?_⟩
  exact iSup_le fun x => iSup_le fun hx => le_iSup_of_le x
    (le_iSup_of_le (mem_iUnion.mpr ⟨n,hx⟩) le_rfl)

theorem no_collapse (hv : PartitionName v) (big : ℵ₀ < #X) :
    (⨅ x, ⨆ i, v i x) = ⊥ := by
  refine cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ l
  obtain ⟨q,qp,S,c,h⟩ := countable_cover hv p
  have all : Set.univ ⊆ S := by
    intro x _
    obtain ⟨i,nz⟩ := compatible_piece (v := fun i => v i x) (cone_pos q)
      ((cone_mono qp).trans (l.trans (iInf_le _ x)))
    exact event_of_compatible (T := (· ∈ S)) hv nz (h i)
  exact big.not_ge ((mk_univ (α := X)).ge.trans (le_aleph0_iff_set_countable.mpr (c.mono all)))

theorem no_countable_cofinal [Preorder X] (hv : PartitionName v) (big : ℵ₀ < Order.cof X) :
    (⨅ x, ⨆ i, event (v i) (fun y => x ≤ y)) = ⊥ := by
  refine cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ l
  obtain ⟨q,qp,S,c,h⟩ := countable_cover hv p
  have co : IsCofinal S := by
    intro x
    obtain ⟨i,nz⟩ := compatible_piece (v := fun i => event (v i) (fun y => x ≤ y))
      (cone_pos q) ((cone_mono qp).trans (l.trans (iInf_le _ x)))
    obtain ⟨a,ha⟩ := hv.possible nz i
    have mem := event_of_compatible (T := (· ∈ S)) hv ha (inf_le_left.trans (h i))
    exact ⟨a,mem,event_of_compatible (T := (x ≤ ·)) hv ha inf_le_right⟩
  exact big.not_ge ((Order.cof_le co).trans (le_aleph0_iff_set_countable.mpr c))

end Sacks


end InfinitaryCombinatorics.Forcing
