import Formalizations.CHBracket.RamseyGraphs

/-!
# Coded predicates and evaluation of an entire row

The five parameters are the index ordinal, two projections, the
encoded predicate and the code of truth. These five parameters define one
relation in the source.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}} {n : ℕ}
namespace Measured

def holds (x y k l r f t : Z) :=
  ∃ z ∈ k, z.pair x ∈ l ∧ z.pair y ∈ r ∧ z.pair t ∈ f

def rowTest (x y k l r f t : Fin n) : Test n :=
  .exIn k (.both (.edge l.succ 0 x.succ)
    (.both (.edge r.succ 0 y.succ) (.edge f.succ 0 t.succ)))

def bit (h : κ.IsInaccessible) (p : Stage κ → Stage κ → Prop) :=
  fun a => number h (flatten h p a)

def rowData (h : κ.IsInaccessible) (p : Stage κ → Stage κ → Prop) : Fin 5 → Z :=
  ![K κ,graph (firstCoord h),graph (secondCoord h),graph (bit h p),idx (number h True)]

variable {h : κ.IsInaccessible} {p : Stage κ → Stage κ → Prop} {C : Measured κ}

theorem Prepared.data (s : C.Prepared h) (a : bit h p ∈ C.S) (k : Fin 5) :
    rowData h p k ∈ C.W.U := by
  fin_cases k <;> [exact C.base;exact s.left;exact s.right;exact a;exact C.src _]

def atRow (ρ : Fin 5 → Z) (x y : Z) := holds x y (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)

theorem row_iff (i j : Stage κ) : atRow (rowData h p) (idx i) (idx j) ↔ p i j := by
  have small : #Prop ≤ κ := by simpa [mk_Prop] using (h.nat_lt 2).le
  change holds (idx i) (idx j) (K κ) (graph (firstCoord h)) (graph (secondCoord h))
    (graph (bit h p)) (idx (number h True)) ↔ _
  rw [holds,exK]
  simp only [graph_iff,← and_assoc,coordinates,exists_eq_left',
    bit,flatten_indices,(number_inj h small).eq_iff,eq_iff_iff,iff_true]

theorem Prepared.relation (s : C.Prepared h) (a : bit h p ∈ C.S) :
    ∃ R ∈ C.W.U, ∀ i j, rowOf R i j ↔ p i j :=
  by
    refine C.table (rowTest 1 0 2 3 4 5 6) (rowData h p) (s.data a) p ?_
    intro i j
    change atRow (rowData h p) (idx i) (idx j) ↔ _
    exact row_iff (h := h) (p := p) i j

theorem Prepared.rowMeet (s : C.Prepared h) (a : bit h p ∈ C.S)
    {Y : Type} (sz : #Y < κ) (f : Y → Stage κ) (u : ∀ y, ∀ᶠ j in C.U, p (f y) j) :
    ∀ᶠ j in C.U, ∀ y, p (f y) j := by
  obtain ⟨_,m,e⟩ := s.relation a
  exact (C.manyRows h.isRegular m sz f fun y =>
    (u y).mono fun j => (e _ j).mpr).mono fun j v y => (e _ j).mp (v y)

end Measured

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
