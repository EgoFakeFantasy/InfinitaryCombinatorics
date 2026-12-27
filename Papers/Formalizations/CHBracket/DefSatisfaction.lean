import Formalizations.CHBracket.InternalSelection

/-!
# Substitution into formulas of the membership language

This is a metatheorem for each actual formula. No truth predicate
for the source is being postulated inside the source.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower
variable {W : World} {n m : ℕ}

theorem DefFun.same {f g : Vars W n → Val W} (a : DefFun W f) (b : DefFun W g) :
    DefRel W (fun ρ => ∀ y : Val W, y.val ∈ (f ρ).val ↔ y.val ∈ (g ρ).val) :=
  (((var 0).mem (a.pull Fin.succ)).iffE ((var 0).mem (b.pull Fin.succ))).all

def DefEnv (W : World) (η : Vars W m → Env W.M n) : Prop :=
  (∀ i, DefFun W (fun ρ => (η ρ).bound i)) ∧
  (∀ i, DefFun W (fun ρ => (η ρ).free i))

theorem DefEnv.term {η : Vars W m → Env W.M n} (a : DefEnv W η) (t : Term n) :
    DefFun W (fun ρ => t.eval (η ρ)) := by
  cases t with
  | bound i => exact a.1 i
  | free i => exact a.2 i

theorem DefEnv.push {η : Vars W m → Env W.M n} (a : DefEnv W η) :
    DefEnv W (fun ρ : Vars W (m+1) => (η (Fin.tail ρ)).push (ρ 0)) := by
  refine ⟨fun i => ?_,fun i => (a.2 i).pull Fin.succ⟩
  cases i using Fin.cases with
  | zero => exact DefFun.var 0
  | succ j => exact (a.1 j).pull Fin.succ

def DefSchema (W : World) (φ : Formula 1 n) : Prop :=
  ∀ {t : ℕ} {η : Vars W t → Env W.M n}, DefEnv W η →
    DefRel W (fun ρ => Formula.satisfies (η ρ) φ)

private theorem general {s : ℕ} (φ : Formula s n) (e : s = 1) :
    DefSchema W (e ▸ φ : Formula 1 n) := by
  induction φ with
  | falsum =>
    subst_vars
    intro t η _
    simp only [Formula.satisfies_falsum_iff]
    exact DefRel.trivial.neg.congr fun _ => by simp
  | truth =>
    subst_vars
    intro t η _
    simp only [Formula.satisfies_truth_iff]
    exact DefRel.trivial
  | mem x y =>
    subst_vars
    intro t η a
    simp only [Formula.satisfies_mem_iff]
    exact (a.term x).mem (a.term y)
  | atom k h b =>
    subst_vars
    intro t η a
    cases k with
    | extensionalEq =>
      simp only [Formula.satisfies_atom_extensionalEq_iff]
      exact (a.term _).same (a.term _)
    | subset =>
      simp only [Formula.satisfies_atom_subset_iff]
      exact (a.term _).subset (a.term _)
  | neg φ h =>
    subst_vars
    intro t η a
    simp only [Formula.satisfies_neg_iff]
    exact (h a).neg
  | forallE φ h =>
    subst_vars
    intro t η a
    simp only [Formula.satisfies_forall_iff]
    refine (h a.push).all.congr fun ρ => ?_
    simp only [Fin.tail_cons,Fin.cons_zero]
    rfl
  | existsE φ h =>
    subst_vars
    intro t η a
    simp only [Formula.satisfies_exists_iff]
    refine (h a.push).existsE.congr fun ρ => ?_
    simp only [Fin.tail_cons,Fin.cons_zero]
    rfl
  | conj φ ψ h j =>
    subst_vars
    intro t η a
    simp only [Formula.satisfies_conj_iff]
    exact (h a).both (j a)
  | disj φ ψ h j =>
    subst_vars
    intro t η a
    simp only [Formula.satisfies_disj_iff]
    exact (h a).either (j a)
  | imp φ ψ h j =>
    subst_vars
    intro t η a
    simp only [Formula.satisfies_imp_iff]
    exact (h a).imp (j a)
  | iff φ ψ h j =>
    subst_vars
    intro t η a
    simp only [Formula.satisfies_iff_iff]
    exact (h a).iffE (j a)

theorem definable (W : World) (φ : Formula 1 n) : DefSchema W φ := general φ rfl

end InternalPower

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
