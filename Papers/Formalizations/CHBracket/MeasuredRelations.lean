import Formalizations.CHBracket.RamseyHulls

/-!
# Arbitrary binary relations from three unary graphs

The pairing here is available at every uncountable cardinal. This
precedes the derivation of inaccessibility from measured graphs.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}

theorem MeasuredGraphs.relation (m : MeasuredGraphs κ) (u : ℵ₀ < κ)
    (p : Stage κ → Stage κ → Prop) :
    ∃ C : Measured κ, ∃ R ∈ C.W.U, ∀ i j, rowOf R i j ↔ p i j := by
  have nz := (aleph0_pos.trans u).ne'
  obtain ⟨x⟩ : Nonempty (Stage κ) := mk_ne_zero_iff.mp ((mk_ord_toType κ).trans_ne nz)
  let := noMax u
  obtain ⟨y,l⟩ := exists_gt x
  let c := codec u
  let left := fun k => (c.symm k).1
  let right := fun k => (c.symm k).2
  let flag := fun k => if p (left k) (right k) then y else x
  let F : Fin 3 → Stage κ → Stage κ := ![left,right,flag]
  obtain ⟨C,h⟩ := m (mk_le_aleph0.trans u.le) F
  let ρ := ![K κ,graph left,graph right,graph flag,idx y]
  have a : ∀ i, ρ i ∈ C.W.U := by
    intro i
    fin_cases i <;> [exact C.base;exact h 0;exact h 1;exact h 2;exact C.src _]
  refine ⟨C,C.table (Measured.rowTest 1 0 2 3 4 5 6) ρ a p ?_⟩
  intro i j
  change (∃ z ∈ K κ, z.pair (idx i) ∈ graph left ∧ z.pair (idx j) ∈ graph right ∧
    z.pair (idx y) ∈ graph flag) ↔ _
  simp only [exK,graph_iff]
  constructor
  · rintro ⟨k,rfl,rfl,w⟩
    by_contra e
    exact l.ne (by simpa only [flag,ite_eq_right e] using w)
  intro w
  exact ⟨c (i,j),by simp [left,right,flag,w]⟩

namespace Measured
variable (C : Measured κ)

theorem stabilized {R} (r : R ∈ C.W.U) (a : Stage κ) :
    ∃ T : Set (Stage κ), ∀ᶠ j in C.U, ∀ i < a, rowOf R i j ↔ i ∈ T := by
  let T := {i | ∀ᶠ j in C.U, rowOf R i j}
  have t : subsetCode T ∈ C.W.U := C.amenable R r
  let q : Test 4 := .equiv (.edge 2 1 0) (.mem 1 3)
  obtain ⟨_,m,e⟩ := C.table q ![R,subsetCode T] (by intro i;fin_cases i <;> [exact r;exact t])
    (fun i j => rowOf R i j ↔ i ∈ T)
    (fun i j => iff_congr Iff.rfl (mem_code (s := T) (i := i)))
  refine ⟨T,C.before m e a ?_⟩
  intro i _
  have d := C.decides (.edge 1 2 0) ![R,idx i] (by intro k;fin_cases k <;> [exact r;exact C.src _])
    (rowOf R i) fun _ => Iff.rfl
  rcases d with b|b
  · exact b.mono fun _ h => iff_of_true h b
  have bad : i ∉ T := fun h => by
    obtain ⟨_,l,w⟩ := ((show ∀ᶠ j in C.U, rowOf R i j from h).and b).exists
    exact w l
  exact b.mono fun _ h => iff_of_false h bad

end Measured

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
