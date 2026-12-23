import Formalizations.UniversalNull.GroundAssignment
import InfinitaryCombinatorics.Forcing.Boolean.Soundness

/-! For every positive condition, the predicate of forcing a formula
inside the small-graph ground model is exactly the Boolean inequality.
This includes all formulas with parameters and the original sentences. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

variable {B : Type u} [CompleteBooleanAlgebra B] {n a : ℕ}

theorem ground_formula (φ : Formula a n) {ρ : Env sg_structure.{u} n} {σ : Assignment B n}
    (h : GroundAssignment ρ σ) :
    CodeWeight ρ (force_code_m φ) (Boolean.value σ φ) := by
  induction φ with
  | falsum =>
    intro p hp
    simp only [force_code_m,Code_d,Formula.satisfies_falsum_iff,Boolean.value,le_bot_iff,hp]
  | truth =>
    intro p _
    simp only [force_code_m,Code_d,Formula.satisfies_truth_iff,Boolean.value,le_top]
  | mem s t => exact CodeWeight.mem (h s) (h t)
  | atom r _ ts =>
    cases r with
    | extensionalEq => exact CodeWeight.eqv (h (ts 0)) (h (ts 1))
    | subset => exact CodeWeight.sub (h (ts 0)) (h (ts 1))
  | neg _ ih => exact (ih h).neg
  | conj _ _ ih jh => exact (ih h).conj (jh h)
  | disj _ _ ih jh => exact (ih h).disj (jh h)
  | imp _ _ ih jh => exact (ih h).imp (jh h)
  | iff _ _ ih jh => exact ((ih h).imp (jh h)).conj ((jh h).imp (ih h))
  | forallE φ ih =>
    exact CodeWeight.all (v := fun x => Boolean.value (σ.push x) φ) fun x => ih (h.push x)
  | existsE φ ih =>
    exact CodeWeight.ex (v := fun x => Boolean.value (σ.push x) φ) fun x => ih (h.push x)

theorem ground_sentence_iff (s : Sentence) (ρ : Env sg_structure.{u} 0) {p : B} (hp : p ≠ ⊥) :
    Forces_d sg_structure (groundCarrier B) (groundOrder B) (groundLabel (⊥ : B))
      s.formula ρ (groundLabel p) ↔ p ≤ Boolean.sentence B s := by
  let x : Name B := Classical.choice inferInstance
  let σ : Assignment B 0 := ⟨Fin.elim0,fun _ => x⟩
  let η : Env sg_structure.{u} 0 := ⟨Fin.elim0,fun _ => groundName x⟩
  have a : GroundAssignment η σ := by
    intro i
    cases i with
    | bound j => exact Fin.elim0 j
    | free _ => rfl
  exact (forces_env_l sg_extensional s.formula s.freeClosed ρ η (fun i => Fin.elim0 i) _).trans
    (ground_formula s.formula a p hp)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
