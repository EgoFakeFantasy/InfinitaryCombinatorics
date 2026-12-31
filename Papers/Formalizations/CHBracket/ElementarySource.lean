import Formalizations.CHBracket.ElementaryTest
import Formalizations.CHBracket.ElementaryPart

/-!
# Full elementarity of the selected submodel

Apply the criterion to the membership language, and transfer the
axioms of ZFC without power set with every assignment.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace Candidate
variable {V : World} {n : ℕ} (C : Candidate V)

private theorem general {s : ℕ} (φ : Formula s n) (v : s = 1) :
    C.agrees (v ▸ φ : Formula 1 n) := by
  induction φ with
  | falsum => subst_vars;intro ρ;simp only [Formula.satisfies_falsum_iff]
  | truth => subst_vars;intro ρ;simp only [Formula.satisfies_truth_iff]
  | mem x y =>
    subst_vars
    intro ρ
    rw [Formula.satisfies_mem_iff,Formula.satisfies_mem_iff,C.term,C.term]
    rfl
  | atom t h a =>
    subst_vars
    intro ρ
    cases t with
    | extensionalEq =>
      simp only [Formula.satisfies_atom_extensionalEq_iff,C.term]
      exact C.same _ _
    | subset =>
      simp only [Formula.satisfies_atom_subset_iff,C.term]
      exact C.incl _ _
  | neg φ h =>
    subst_vars
    intro ρ
    simp only [Formula.satisfies_neg_iff,h ρ]
  | forallE φ h => subst_vars; exact C.univ h
  | existsE φ h => subst_vars; exact C.ex h
  | conj φ ψ h k =>
    subst_vars
    intro ρ
    simp only [Formula.satisfies_conj_iff,h ρ,k ρ]
  | disj φ ψ h k =>
    subst_vars
    intro ρ
    simp only [Formula.satisfies_disj_iff,h ρ,k ρ]
  | imp φ ψ h k =>
    subst_vars
    intro ρ
    simp only [Formula.satisfies_imp_iff,h ρ,k ρ]
  | iff φ ψ h k =>
    subst_vars
    intro ρ
    simp only [Formula.satisfies_iff_iff,h ρ,k ρ]

theorem holds (φ : Formula 1 n) : C.agrees φ := C.general φ rfl

theorem models : C.model.Models Minus := by
  refine ⟨C.extensional,fun s h => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro ρ
  let v : Env C.model 0 := ⟨Fin.elim0,ρ⟩
  apply (C.holds s.formula v).mpr
  have eq : C.transport v = (⟨Fin.elim0,C.f ∘ ρ⟩ : Env V.M 0) :=
    congrArg₂ (@Env.mk V.M 0) (funext fun i => i.elim0) rfl
  rw [eq]
  exact V.theory.2 _ h _

def part : Part V := ⟨C.X,C.inh,C.sub,C.models,fun φ ρ => C.holds φ ρ⟩

end Candidate

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
