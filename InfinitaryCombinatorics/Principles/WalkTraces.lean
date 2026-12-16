import InfinitaryCombinatorics.Principles.Walks
import InfinitaryCombinatorics.Principles.LowerTrace

/-! The old word and tape use exactly the steps of the new upper trace.
A closed row accumulating at the target must hit it on the next step. -/
namespace InfinitaryCombinatorics
open Set Cardinal Ordinal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}

namespace WalkSystem
variable (W : WalkSystem κ X)

theorem word_length (i z : X) : (W.word i z).length = (W.rows.upper i z).length := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    rw [word,WalkRows.upper]
    split
    · next h => exact congrArg Nat.succ (ih _ (W.step_lt h))
    rfl

theorem tape_cuts (i z : X) :
    (W.tape i z).map Subtype.val = (W.rows.upper i z).map (fun y => W.C y ∩ Iio i) := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    rw [tape,WalkRows.upper]
    split
    · next h =>
      simp only [List.map_cons]
      exact congrArg (List.cons (W.C z ∩ Iio i)) (ih _ (W.step_lt h))
    rfl

theorem tape_length (i z : X) : (W.tape i z).length = (W.word i z).length := by
  simpa only [List.length_map,W.word_length] using congrArg List.length (W.tape_cuts i z)

/-- Short rows of type at most ω have finite cuts strictly below each level. -/
theorem finiteCuts_of_countable (small : κ ≤ ℵ₀) : W.rows.FiniteCuts := by
  intro i z h
  have e : #(W.C z ∩ Iio i : Set X) < ℵ₀ := by
    rw [← card_type (α := ↥(W.C z ∩ Iio i)) LT.lt,← W.rank_eq h]
    exact (lt_ord.mp ((typein_lt_type _ (W.pos h)).trans_le (W.short z))).trans_le small
  exact Set.finite_coe_iff.mp (lt_aleph0_iff_finite.mp e)

end WalkSystem

namespace ClubSequence

omit [WellFoundedLT X] in
/-- Maximal limit rows and singleton successor rows give a canonical
example on any well-order, including orders with long initial segments. -/
noncomputable def full (X : Type u) [LinearOrder X] : ClubSequence X :=
  ofLimits Iio fun z hz => by
    refine ⟨Subset.rfl,⟨hz.1,?_⟩,fun _ lt _ => lt⟩
    intro i l
    obtain ⟨t,_,a,b⟩ := hz.2 i l
    exact ⟨t,b,a,b⟩

variable (D : ClubSequence X)

theorem step_of_cover {i z : X} (h : i ⋖ z) : D.step h.lt = i :=
  (D.toWalkRows.step_eq_iff h.lt).mpr (by rw [D.successor h]; exact mem_singleton _)

theorem step_of_acc {i z : X} (l : i < z) (acc : i ∈ PcfProject.StrictLimitPoints (D.C z)) :
    D.step l = i := by
  apply (D.toWalkRows.step_eq_iff l).mpr
  by_cases hz : z ∈ PcfProject.StrictLimitPoints Set.univ
  · exact (D.club z hz).2.2 i l acc
  obtain ⟨a,ha,_⟩ := predecessor l hz
  have cov : a ⋖ z := ⟨ha.1,fun _ gt lt => gt.not_ge (ha.2 _ lt)⟩
  rw [D.successor cov] at acc
  exact (WalkRows.no_acc_of_finite_cut ((finite_singleton a).inter_of_left _) acc).elim

/-- Equality at a positive target occurs precisely at an accumulating final step. -/
theorem lower_target_iff {i z : X} (pos : ∃ x, x < i) :
    i ∈ D.lower i z ↔ ∃ a ∈ D.upper i z, i ∈ PcfProject.StrictLimitPoints (D.C a) ∧
      D.walk i a = [a,i] := by
  rw [D.toWalkRows.target_mem_lower pos]
  constructor
  · rintro ⟨a,ha,h⟩
    have l := (D.toWalkRows.upper_bounds ha).1
    exact ⟨a,ha,h,by rw [D.toWalkRows.walk_cons l,D.step_of_acc l h,D.toWalkRows.walk_self]⟩
  rintro ⟨a,ha,h,_⟩
  exact ⟨a,ha,h⟩

theorem full_target {i z : X} (hz : z ∈ PcfProject.StrictLimitPoints Set.univ)
    (hi : i ∈ PcfProject.StrictLimitPoints Set.univ) (l : i < z) :
    i ∈ (full X).lower i z := by
  refine ((full X).toWalkRows.target_mem_lower hi.1).mpr ⟨z,?_,?_⟩
  · rw [(full X).toWalkRows.upper_cons l]
    exact List.mem_cons_self
  have e : (full X).C z = Iio z := by
    classical
    change (if z ∈ PcfProject.StrictLimitPoints Set.univ then Iio z else predecessors z) = _
    exact ite_eq_left hz
  rw [e]
  refine ⟨hi.1,fun x lt => ?_⟩
  obtain ⟨y,_,a,b⟩ := hi.2 x lt
  exact ⟨y,b.trans l,a,b⟩

end ClubSequence
end InfinitaryCombinatorics
