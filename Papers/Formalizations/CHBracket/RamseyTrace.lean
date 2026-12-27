import Formalizations.CHBracket.RamseyRow

/-!
# Reading the trace of a coded predicate

Weak amenability returns an actual subset of the index ordinal.
Its indicator graph can therefore be formed in the same source.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}

namespace Measured

variable {h : κ.IsInaccessible} {p : Stage κ → Stage κ → Prop} {C : Measured κ}

theorem indicator (C : Measured κ) (h : κ.IsInaccessible) (P : Stage κ → Prop)
    (m : subsetCode {i | P i} ∈ C.W.U) : (fun i => number h (P i)) ∈ C.S := by
  let q : Test 5 := .either (.both (.mem 1 2) (.eq 3 0))
    (.both (.neg (.mem 1 2)) (.eq 4 0))
  refine World.graph_of C.base q ![subsetCode {i | P i},idx (number h True),
    idx (number h False)] ?_ _ ?_
  · intro j
    fin_cases j <;> [exact m; exact C.src _; exact C.src _]
  intro i j
  change (idx i ∈ subsetCode {i | P i} ∧ idx (number h True) = idx j ∨
    idx i ∉ subsetCode {i | P i} ∧ idx (number h False) = idx j) ↔ _
  by_cases d : P i <;> simp [mem_code,idx_inj.eq_iff,d]

theorem Prepared.trace (s : C.Prepared h) (a : bit h p ∈ C.S) :
    (fun i => number h (∀ᶠ j in C.U, p i j)) ∈ C.S := by
  obtain ⟨R,m,e⟩ := s.relation a
  have d : rowOf (κ := κ) R = p := funext fun i => funext fun j => propext (e i j)
  have u := C.amenable R m
  rw [d] at u
  exact C.indicator h _ u

end Measured

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
