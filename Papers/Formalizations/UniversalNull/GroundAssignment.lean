import Formalizations.UniversalNull.GroundOperations
import InfinitaryCombinatorics.Forcing.Boolean.Formula

/-! Assignments for the two semantics correspond term by term.
The subset symbol ranges over all names in each interpretation. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

variable {B : Type u} [CompleteBooleanAlgebra B] {n : ℕ}
    {ρ : Env sg_structure.{u} n} {σ : Assignment B n}

def GroundAssignment (ρ : Env sg_structure.{u} n) (σ : Assignment B n) :=
  ∀ t : Term n, t.eval ρ = groundName (Boolean.term σ t)

theorem GroundAssignment.push (a : GroundAssignment ρ σ) (x : Name B) :
    GroundAssignment (ρ.push (groundName x)) (σ.push x) := by
  intro t
  cases t with
  | free i => exact a (.free i)
  | bound i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact a (.bound j)

theorem CodeWeight.mem {s t : Term n} {x y : Name B}
    (a : s.eval ρ = groundName x) (b : t.eval ρ = groundName y) :
    CodeWeight ρ (mem_code_m s t) (Name.mem x y) := by
  intro p _
  rw [code_mem_l sg_structure sg_extensional,a,b]
  exact ground_mem_iff x y p

theorem CodeWeight.eqv {s t : Term n} {x y : Name B}
    (a : s.eval ρ = groundName x) (b : t.eval ρ = groundName y) :
    CodeWeight ρ (eq_code_m s t) (Name.eqv x y) := by
  intro p _
  rw [code_eq_l sg_structure sg_extensional,a,b]
  exact ground_eq_iff x y p

theorem CodeWeight.sub {s t : Term n} {x y : Name B}
    (a : s.eval ρ = groundName x) (b : t.eval ρ = groundName y) :
    CodeWeight ρ (all_code_m (imp_code_m (mem_code_m .newest s.weaken)
      (mem_code_m .newest t.weaken))) (⨅ z, Name.mem z x ⇨ Name.mem z y) := by
  refine CodeWeight.all (v := fun z => Name.mem z x ⇨ Name.mem z y) fun z => ?_
  apply CodeWeight.imp
  · exact CodeWeight.mem (by rw [Definitional.Term.eval_newest])
      (by rw [Definitional.Term.eval_weaken,a])
  exact CodeWeight.mem (by rw [Definitional.Term.eval_newest])
    (by rw [Definitional.Term.eval_weaken,b])

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
