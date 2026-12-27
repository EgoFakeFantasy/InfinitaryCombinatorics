import Formalizations.CHBracket.RamseyRow

/-!
# Definable least witnesses for nonempty rows

An empty row uses its own index as a default. This convention makes
the selector total without adding a further parameter.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

namespace Measured
variable {κ : Cardinal.{0}} {h : κ.IsInaccessible} {p : Stage κ → Stage κ → Prop}
  {C : Measured κ}

def selected (p : Stage κ → Stage κ → Prop) (i j : Stage κ) :=
  p i j ∧ (∀ y < j, ¬ p i y) ∨ i = j ∧ ¬ ∃ y, p i y

theorem select_one (p : Stage κ → Stage κ → Prop) (i : Stage κ) :
    ∃ j, selected p i j := by
  by_cases b : ∃ y, p i y
  · let s := {y | p i y}
    have t : s.Nonempty := b
    exact ⟨_, .inl ⟨wellFounded_lt.min_mem s t,
      fun y l h => (wellFounded_lt.not_lt_min s (show y ∈ s from h)) l⟩⟩
  exact ⟨i,.inr ⟨rfl,b⟩⟩

theorem selected.unique {i j k : Stage κ} (a : selected p i j) (b : selected p i k) : j = k := by
  rcases a with ⟨x,hx⟩ | ⟨rfl,hx⟩ <;> rcases b with ⟨y,hy⟩ | ⟨rfl,hy⟩
  · exact le_antisymm (le_of_not_gt fun t => hx _ t y) (le_of_not_gt fun t => hy _ t x)
  · exact (hy ⟨_,x⟩).elim
  · exact (hx ⟨_,y⟩).elim
  · rfl

def selectorTest : Test 7 :=
  .either
    (.both (rowTest 1 0 2 3 4 5 6)
      (.allIn 2 (.thenP (.mem 0 1) (.neg (rowTest 2 0 3 4 5 6 7)))))
    (.both (.eq 1 0) (.neg (.exIn 2 (rowTest 2 0 3 4 5 6 7))))

theorem selector_iff (W : World) (i j : Stage κ) :
    selectorTest.eval W (Fin.cons (idx j) (Fin.cons (idx i) (rowData h p))) ↔
      selected p i j := by
  change (atRow (rowData h p) (idx i) (idx j) ∧
      (∀ z ∈ K κ, z ∈ idx j → ¬ atRow (rowData h p) (idx i) z) ∨
    idx i = idx j ∧ ¬ ∃ z ∈ K κ, atRow (rowData h p) (idx i) z) ↔ _
  simp only [allK,exK,idx_lt,idx_inj.eq_iff,row_iff,selected]

theorem Prepared.chooseRow (s : C.Prepared h) (a : bit h p ∈ C.S) :
    ∃ f ∈ C.S, ∀ i, (∃ j, p i j) → p i (f i) := by
  choose f b using select_one p
  refine ⟨f,World.graph_of C.base selectorTest (rowData h p) (s.data a) f ?_,
    fun i e => ((b i).resolve_right (fun z => z.2 e)).1⟩
  intro i j
  rw [selector_iff]
  exact ⟨fun t => (b i).unique t,fun e => e ▸ b i⟩

end Measured

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
