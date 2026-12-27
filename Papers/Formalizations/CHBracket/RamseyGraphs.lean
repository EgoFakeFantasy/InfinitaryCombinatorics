import Formalizations.CHBracket.MeasuredCountable

/-!
# The functions measured in one model

Membership of the graph in the source expresses the local restriction
on functions. Projections of the chosen external bijection are supplied
as two parameters. Their graphs define the forward pairing.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}

namespace Measured

variable (C : Measured κ) {f g : Stage κ → Stage κ}

def S := {v : Stage κ → Stage κ | graph v ∈ C.W.U}

theorem ident : id ∈ C.S := by
  refine World.graph_of C.base (.eq 1 0) ![] (fun i => Fin.elim0 i) _ ?_
  exact fun _ _ => idx_inj.eq_iff

theorem const (i : Stage κ) : (fun _ => i) ∈ C.S := by
  refine World.graph_of C.base (.eq 2 0) ![idx i] ?_ _ (fun _ _ => idx_inj.eq_iff)
  intro j
  fin_cases j
  exact C.src _

theorem compose (a : f ∈ C.S) (b : g ∈ C.S) : (fun i => f (g i)) ∈ C.S := by
  let p : Test 5 := .exIn 2 (.both (.edge 5 2 0) (.edge 4 0 1))
  refine World.graph_of C.base p ![K κ,graph f,graph g] ?_ _ ?_
  · intro j
    fin_cases j <;> [exact C.base; exact a; exact b]
  intro i j
  change (∃ z ∈ K κ, (idx i).pair z ∈ graph g ∧ z.pair (idx j) ∈ graph f) ↔ _
  simp only [exK,graph_iff,exists_eq_left']

def compare (p : Test 2) : Test 4 :=
  .exIn 1 (.exIn 2 (.both (.edge 4 2 1)
    (.both (.edge 5 2 0) (p.sub ![1,0]))))

theorem less (a : f ∈ C.S) (b : g ∈ C.S) :
    (∀ᶠ i in C.U, f i < g i) ∨ ∀ᶠ i in C.U, g i ≤ f i := by
  simp only [← not_lt]
  refine C.decides (compare (.mem 0 1)) ![K κ,graph f,graph g] ?_ (fun i => f i < g i) ?_
  · intro j
    fin_cases j <;> [exact C.base; exact a; exact b]
  intro i
  change (∃ x ∈ K κ, ∃ y ∈ K κ, (idx i).pair x ∈ graph f ∧
    (idx i).pair y ∈ graph g ∧ x ∈ y) ↔ _
  simp only [exK,graph_iff,idx_lt,exists_and_left,exists_eq_left']

theorem same (a : f ∈ C.S) (b : g ∈ C.S) :
    (∀ᶠ i in C.U, f i = g i) ∨ ∀ᶠ i in C.U, f i ≠ g i := by
  refine C.decides (compare (.eq 0 1)) ![K κ,graph f,graph g] ?_ (fun i => f i = g i) ?_
  · intro j
    fin_cases j <;> [exact C.base; exact a; exact b]
  intro i
  change (∃ x ∈ K κ, ∃ y ∈ K κ, (idx i).pair x ∈ graph f ∧
    (idx i).pair y ∈ graph g ∧ x = y) ↔ _
  simp only [exK,graph_iff,idx_inj.eq_iff,exists_and_left,exists_eq_left']

variable {h : κ.IsInaccessible}

def firstCoord (h : κ.IsInaccessible) (x : Stage κ) := ((indices h).symm x).1

def secondCoord (h : κ.IsInaccessible) (x : Stage κ) := ((indices h).symm x).2

structure Prepared (h : κ.IsInaccessible) : Prop where
  left : firstCoord h ∈ C.S
  right : secondCoord h ∈ C.S

variable {C} (s : C.Prepared h)

theorem coordinates {i j k : Stage κ} :
    firstCoord h k = i ∧ secondCoord h k = j ↔ indices h (i,j) = k := by
  rw [@eq_comm _ (indices h (i,j)),← (indices h).symm_apply_eq,Prod.ext_iff]
  rfl

theorem Prepared.pair (s : C.Prepared h) (a : f ∈ C.S) (b : g ∈ C.S) :
    (fun i => indices h (f i,g i)) ∈ C.S := by
  let p : Test 7 := .exIn 2 (.exIn 3 (.both (.edge 5 3 1)
    (.both (.edge 6 3 0) (.both (.edge 7 2 1) (.edge 8 2 0)))))
  refine World.graph_of C.base p ![K κ,graph f,graph g,
    graph (firstCoord h),graph (secondCoord h)] ?_ _ ?_
  · intro j
    fin_cases j <;> [exact C.base;exact a;exact b;exact s.left;exact s.right]
  intro i j
  change (∃ x ∈ K κ, ∃ y ∈ K κ, (idx i).pair x ∈ graph f ∧
    (idx i).pair y ∈ graph g ∧ (idx j).pair x ∈ graph (firstCoord h) ∧
    (idx j).pair y ∈ graph (secondCoord h)) ↔ _
  simp only [exK,graph_iff,exists_and_left,exists_eq_left',coordinates]

theorem boundedValue (a : f ∈ C.S) (k : Stage κ)
    (u : ∀ᶠ i in C.U, f i < k) : ∃ b, ∀ᶠ i in C.U, f i = b := by
  by_contra bad
  have ne (b : Stage κ) (_ : b < k) : ∀ᶠ i in C.U, f i ≠ b :=
    (C.same a (C.const b)).resolve_left fun e => bad ⟨b,e⟩
  obtain ⟨_,m,d⟩ := C.table (.neg (.edge 2 0 1)) ![graph f]
    (by intro j; fin_cases j; exact a) (fun b i => f i ≠ b) (fun _ _ => not_congr graph_iff)
  obtain ⟨i,e,w⟩ := (u.and (C.before m d k ne)).exists
  exact w _ e rfl

end Measured

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
