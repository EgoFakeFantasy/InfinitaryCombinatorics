import Formalizations.CHBracket.World

/-!
# Isomorphisms of membership structures

The interpretation of the two atomic predicates of YesMetaZFC is
transported along the same bijection as the quantifiers.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

structure MembershipIso (A B : Structure.{1}) where
  f : A.Domain ≃ B.Domain
  exactMem : ∀ x y, A.mem x y ↔ B.mem (f x) (f y)

namespace MembershipIso
variable {A B : Structure.{1}} {n : ℕ} (e : MembershipIso A B)

def transport (ρ : Env A n) : Env B n := ⟨e.f ∘ ρ.bound,e.f ∘ ρ.free⟩

theorem term (ρ : Env A n) (t : Term n) :
    Definitional.Term.eval (e.transport ρ) t = e.f (Definitional.Term.eval ρ t) := by
  cases t <;> rfl

theorem push (ρ : Env A n) (x : A.Domain) :
    e.transport (ρ.push x) = (e.transport ρ).push (e.f x) := by
  apply congrArg₂ (@Env.mk B _)
  · funext i
    cases i using Fin.cases <;> rfl
  rfl

def agrees (φ : Formula 1 n) :=
  ∀ ρ : Env A n, Formula.satisfies ρ φ ↔ Formula.satisfies (e.transport ρ) φ

private theorem general {s : ℕ} (φ : Formula s n) (v : s = 1) :
    e.agrees (v ▸ φ : Formula 1 n) := by
  induction φ with
  | falsum => subst_vars;intro ρ;simp only [Formula.satisfies_falsum_iff]
  | truth => subst_vars;intro ρ;simp only [Formula.satisfies_truth_iff]
  | mem x y =>
    subst_vars
    intro ρ
    rw [Formula.satisfies_mem_iff,Formula.satisfies_mem_iff,e.term,e.term]
    exact e.exactMem _ _
  | atom t h a =>
    subst_vars
    intro ρ
    cases t with
    | extensionalEq =>
      simp only [Formula.satisfies_atom_extensionalEq_iff,e.term]
      exact e.f.forall_congr fun z => iff_congr (e.exactMem _ _) (e.exactMem _ _)
    | subset =>
      simp only [Formula.satisfies_atom_subset_iff,e.term]
      exact e.f.forall_congr fun z => imp_congr (e.exactMem _ _) (e.exactMem _ _)
  | neg φ h =>
    subst_vars
    intro ρ
    simp only [Formula.satisfies_neg_iff,h ρ]
  | forallE φ h =>
    subst_vars
    intro ρ
    rw [Formula.satisfies_forall_iff,Formula.satisfies_forall_iff]
    exact e.f.forall_congr fun x => by rw [h (ρ.push x),e.push]
  | existsE φ h =>
    subst_vars
    intro ρ
    rw [Formula.satisfies_exists_iff,Formula.satisfies_exists_iff]
    exact e.f.exists_congr fun x => by rw [h (ρ.push x),e.push]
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

theorem holds (φ : Formula 1 n) : e.agrees φ := e.general φ rfl

include e in
theorem models (t : B.Models Minus) (a : Extensional A) : A.Models Minus := by
  refine ⟨a,fun s h => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro ρ
  let v : Env A 0 := ⟨Fin.elim0,ρ⟩
  apply (e.holds s.formula v).mpr
  have eq : e.transport v = (⟨Fin.elim0,e.f ∘ ρ⟩ : Env B 0) :=
    congrArg₂ (@Env.mk B 0) (funext fun i => i.elim0) rfl
  rw [eq]
  exact t.2 _ h _

end MembershipIso

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
