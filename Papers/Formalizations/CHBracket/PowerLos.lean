import Formalizations.CHBracket.PowerWitness

/-!
# Łoś and ZFC without power set in the collapsed target

The induction covers the full YesMetaZFC syntax with all parameter
assignments. Transitivity accounts for extensionality.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower
variable {W : World} {n m : ℕ}

namespace Source
variable (R : Source κ)

def argument (b : Fin n → R.T) (f : ℕ → R.T) : Term n → R.T
  | .bound k => b k
  | .free k => f k

theorem target_argument (b : Fin n → R.T) (f : ℕ → R.T) (x : Term n) :
    Definitional.Term.eval (R.target b f) x = R.out (R.argument b f x) := by
  cases x <;> rfl

theorem source_argument (b : Fin n → R.T) (f : ℕ → R.T) (i : Stage κ) (x : Term n) :
    Definitional.Term.eval (R.source b f i) x = (R.argument b f x).f i := by
  cases x <;> rfl

private theorem general {s : ℕ} (φ : Formula s n) (e : s = 1) :
    R.agrees (e ▸ φ : Formula 1 n) := by
  induction φ with
  | falsum =>
    subst_vars
    intro b f
    simp only [Formula.satisfies_falsum_iff,iff_self,eventually_true]
  | truth =>
    subst_vars
    intro b f
    simp only [Formula.satisfies_truth_iff,iff_self,eventually_true]
  | mem x y =>
    subst_vars
    intro b f
    simp only [Formula.satisfies_mem_iff,target_argument,source_argument]
    exact R.mem _ _
  | atom t h a =>
    subst_vars
    intro b f
    cases t with
    | extensionalEq =>
      simp only [Formula.satisfies_atom_extensionalEq_iff,target_argument,source_argument]
      exact R.same _ _
    | subset =>
      simp only [Formula.satisfies_atom_subset_iff,target_argument,source_argument]
      exact R.incl _ _
  | neg φ h => subst_vars; exact neg h
  | forallE φ h => subst_vars; exact forallE h
  | existsE φ h => subst_vars; exact existsE h
  | conj φ ψ h t =>
    subst_vars
    intro b f
    simp only [Formula.satisfies_conj_iff]
    exact ((h b f).and (t b f)).mono fun _ u => and_congr u.1 u.2
  | disj φ ψ h t =>
    subst_vars
    intro b f
    simp only [Formula.satisfies_disj_iff]
    exact ((h b f).and (t b f)).mono fun _ u => or_congr u.1 u.2
  | imp φ ψ h t =>
    subst_vars
    intro b f
    simp only [Formula.satisfies_imp_iff]
    exact ((h b f).and (t b f)).mono fun _ u => imp_congr u.1 u.2
  | iff φ ψ h t =>
    subst_vars
    intro b f
    simp only [Formula.satisfies_iff_iff]
    exact ((h b f).and (t b f)).mono fun _ u => iff_congr u.1 u.2

theorem los (φ : Formula 1 n) : R.agrees φ := R.general φ rfl

theorem models (e : Extensional R.model) : R.model.Models Minus := by
  refine ⟨e,fun s h => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro ρ
  choose f hf using fun i => R.onto (ρ i)
  obtain ⟨i,hi⟩ := (R.los s.formula Fin.elim0 f).exists
  have a := R.W.theory.2 _ h (R.source Fin.elim0 f i).free
  have b : (R.source Fin.elim0 f i).bound = Fin.elim0 := funext fun j => j.elim0
  have c : R.target Fin.elim0 f = (⟨Fin.elim0,ρ⟩ : Env R.model 0) := by
    unfold target
    exact congrArg₂ (@Env.mk R.model 0) (funext fun j => j.elim0) (funext hf)
  rw [c] at hi
  apply hi.mpr
  have d : R.source Fin.elim0 f i = ⟨Fin.elim0,(R.source Fin.elim0 f i).free⟩ :=
    congrArg₂ (@Env.mk R.W.M 0) b rfl
  rw [d]
  exact a

def world : World := ⟨R.image,R.transitive,⟨R.out R.diag⟩,R.models R.extensional⟩

end Source

end InternalPower

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
