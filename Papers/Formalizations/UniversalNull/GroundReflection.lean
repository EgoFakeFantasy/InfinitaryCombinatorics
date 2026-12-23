import Formalizations.UniversalNull.GroundTruth
import YesMetaZFC.Model.Forcing.TwoStep.Basic
import YesMetaZFC.Model.SetTheory.ProjectReflection
import YesMetaZFC.Model.Forcing.Extension.Generic

/-! A countable elementary substructure retains the actual parameters
and inherits external well-foundedness. Its internal forcing relation
is reflected at every condition for every closed sentence. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

open FirstOrderSemantics

structure ReflectedGround (B : Type u) [CompleteBooleanAlgebra B] where
  M : Structure.{u+1}
  zfc : M.Models ZFC
  enum : ℕ → M.Domain
  onto : Function.Surjective enum
  incl : M.Domain → SG_set.{u}
  inj : Function.Injective incl
  mem : ∀ x y, M.mem x y ↔ incl x ∈ incl y
  elementary : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ ρ : Env M n,
    Formula.satisfies ρ φ ↔
      Formula.satisfies (⟨incl ∘ ρ.bound,incl ∘ ρ.free⟩ : Env sg_structure.{u} n) φ
  D : M.Domain
  R : M.Domain
  z : M.Domain
  one : M.Domain
  carrier : incl D = groundCarrier B
  order : incl R = groundOrder B
  zero : incl z = groundLabel (⊥ : B)
  top : incl one = groundLabel (⊤ : B)
  conditions : Cond_order_d M D R z
  transfer : ∀ (s : Sentence) (η : Env M 0) (p : M.Domain),
    Forces_d M D R z s.formula η p ↔
    Forces_d sg_structure (groundCarrier B) (groundOrder B) (groundLabel (⊥ : B))
      s.formula ⟨Fin.elim0,incl ∘ η.free⟩ (incl p)

theorem reflect_condition {B : Type u} [CompleteBooleanAlgebra B] (b : B) :
    ∃ (G : ReflectedGround B) (p : G.M.Domain), G.incl p = groundLabel b := by
  let ρ : Env sg_structure.{u} 0 := ⟨Fin.elim0,fun _ => SG_set.empty⟩
  let σ := fenv_l ρ (groundCarrier B) (groundOrder B)
    (groundLabel (⊥ : B)) (groundLabel (⊤ : B))
  let τ := σ.push (groundLabel b)
  obtain ⟨A,hA,ha,hE,e,he⟩ := countable_parameters_l sg_structure sg_extensional τ.bound
  let M := reduct A.structure_m
  let a (i : Fin 4) : M.Domain := ⟨σ.bound i,ha i.succ⟩
  let D := a 3
  let R := a 2
  let z := a 1
  let one := a 0
  let δ := ((⟨fun _ => D,fun _ => D⟩ : Env M 1).push R).push z
  have tr {k} (φ : Formula 1 k) (hφ : φ.FreeClosed) (η : Env M k) :=
    submodel_formula_l A hA sg_extensional hE φ hφ η
  have O : Cond_order_d M D R z :=
    (cond_order_sat_l hE δ (.bound 2) (.bound 1) .newest).mp
      ((tr _ (cond_order_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
        ((cond_order_sat_l sg_extensional (submodel_env_l A δ) _ _ _).mpr
          (ground_conditions B)))
  refine ⟨⟨M,(submodel_models_l A hA sg_extensional ZFC).mpr sg_project_zfc,
    e,he,Subtype.val,Subtype.val_injective,fun _ _ => Iff.rfl,
    fun _ h ρ => tr _ h ρ,D,R,z,one,rfl,rfl,rfl,rfl,O,?_⟩,⟨groundLabel b,ha 0⟩,rfl⟩
  intro s η p
  have h := tr (force_code_m s.formula) (force_code_closed_l _ s.freeClosed)
    (fenv_l η D R z p)
  have j : submodel_env_l A η =
      (⟨Fin.elim0,Subtype.val ∘ η.free⟩ : Env sg_structure.{u} 0) := by
    exact congrArg (fun a : Fin 0 → SG_set.{u} =>
      (⟨a,Subtype.val ∘ η.free⟩ : Env sg_structure.{u} 0))
      (Subsingleton.elim (Subtype.val ∘ η.bound) Fin.elim0)
  simp only [fenv_l,submodel_env_push_l,j] at h
  exact h

theorem reflect_algebra (B : Type u) [CompleteBooleanAlgebra B] :
    Nonempty (ReflectedGround B) := by
  obtain ⟨G,_⟩ := reflect_condition (⊤ : B)
  exact ⟨G⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
