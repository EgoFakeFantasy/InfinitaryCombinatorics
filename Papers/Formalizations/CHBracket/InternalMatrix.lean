import Formalizations.CHBracket.PowerEvaluation
import Formalizations.CHBracket.IndexedGraphs

/-!
# Internal arrays for the product ultrapower

A representative for the product is a κ-sequence of κ-sequences
whose entire graph belongs to the source. A uniform definition of
the entries suffices, by two applications of collection.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}


namespace InternalPower
variable {W : World} {n : ℕ}

structure ArrayRep (W : World) (κ : Cardinal.{0}) where
  row : Stage κ → Rep W κ
  book : graphOn (fun i => (row i).code) ∈ W.U

namespace ArrayRep

abbrev cell (a : ArrayRep W κ) (i j : Stage κ) : Val W := (a.row i).f j

/-- Specification of a whole row, with the parameter list unchanged. -/
def rowTest (p : Test (n+3)) : Test (n+3) :=
  let σ : Fin (n+3) → Fin (n+6) :=
    Fin.cons 0 (Fin.cons 1 (Fin.cons 4 fun i => i.succ.succ.succ.succ.succ.succ))
  .all (.equiv (.mem 0 1)
    (.exIn 3 (.ex (.both (.pair 2 1 0) (p.sub σ)))))

theorem rowTest_iff (base : K κ ∈ W.U) (p : Test (n+3)) (ρ : Fin n → Z)
    (f : Stage κ → Val W) (x : Z)
    (e : ∀ j, ∀ y ∈ W.U,
      p.eval W (Fin.cons y (Fin.cons (idx j) (Fin.cons x ρ))) ↔ (f j).val = y)
    (G : Z) (m : G ∈ W.U) :
    (rowTest p).eval W (Fin.cons G (Fin.cons x (Fin.cons (K κ) ρ))) ↔
      graphOn (fun j => (f j).val) = G := by
  let σ : Fin (n+3) → Fin (n+6) :=
    Fin.cons 0 (Fin.cons 1 (Fin.cons 4 fun i => i.succ.succ.succ.succ.succ.succ))
  have shift (v j z : Z) :
      Fin.cons v (Fin.cons j (Fin.cons z (Fin.cons G (Fin.cons x (Fin.cons (K κ) ρ)))))
        ∘ σ = Fin.cons v (Fin.cons j (Fin.cons x ρ)) := by
    funext t
    cases t using Fin.cases with
    | zero => rfl
    | succ t =>
      cases t using Fin.cases with
      | zero => rfl
      | succ t => cases t using Fin.cases <;> rfl
  change (∀ z ∈ W.U, z ∈ G ↔ ∃ j ∈ K κ, ∃ v ∈ W.U, z = j.pair v ∧
    p.eval W (Fin.cons v (Fin.cons j (Fin.cons z (Fin.cons G
      (Fin.cons x (Fin.cons (K κ) ρ))))) ∘ σ)) ↔ _
  simp only [shift]
  have d (z : Z) : (∃ j ∈ K κ, ∃ v ∈ W.U, z = j.pair v ∧
      p.eval W (Fin.cons v (Fin.cons j (Fin.cons x ρ)))) ↔
      z ∈ graphOn (fun j => (f j).val) := by
    rw [graphOn,ZFSet.mem_range]
    constructor
    · rintro ⟨j,u,v,h,rfl,b⟩
      obtain ⟨i,rfl⟩ := entries.mp u
      exact ⟨i,congrArg _ ((e i v h).mp b)⟩
    rintro ⟨i,rfl⟩
    exact ⟨_,entry i,_,(f i).property,rfl,(e i _ (f i).property).mpr rfl⟩
  simp only [d]
  constructor
  · intro t
    apply ZFSet.ext
    intro z
    refine ⟨fun hz => (t _ ?_).mpr hz,fun hz => (t _ (World.down m hz)).mp hz⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact W.pair (World.down base (entry i)) (f i).property
  exact fun e _ _ => by rw [e]

/-- The supplied formula has the variables value, inner index, outer index,
then the fixed parameters, in this order. -/
def tabulate (base : K κ ∈ W.U) (p : Test (n+3)) (ρ : Fin n → Z)
    (h : ∀ t, ρ t ∈ W.U) (f : Stage κ → Stage κ → Val W)
    (e : ∀ i j, ∀ y ∈ W.U, p.eval W (Fin.cons y (Fin.cons (idx j) (Fin.cons (idx i) ρ))) ↔
      (f i j).val = y) : ArrayRep W κ := by
  have m (i : Stage κ) : graphOn (fun j => (f i j).val) ∈ W.U := by
    refine World.indexed base (x := idx) (fun _ => entries) p (Fin.cons (idx i) ρ)
      ?_ _ (fun j => (f i j).property) (e i)
    intro t
    cases t using Fin.cases with
    | zero => exact World.down base (entry i)
    | succ t => exact h t
  refine ⟨fun i => ⟨f i,m i⟩,?_⟩
  refine World.indexed base (x := idx) (fun _ => entries) (rowTest p)
    (Fin.cons (K κ) ρ) ?_ _ m (fun i => rowTest_iff base p ρ (f i) (idx i) (e i))
  intro t
  cases t using Fin.cases with
  | zero => exact base
  | succ t => exact h t

end ArrayRep

end InternalPower
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
