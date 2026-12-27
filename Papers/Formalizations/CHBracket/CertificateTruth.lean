import Formalizations.CHBracket.CertificateTests

/-!
# Every actual formula has a truth set in the certificate

There is no bound on quantifier depth or numbers of parameters.
The proof includes the two derived atoms of the Project language.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

namespace Axiomatization
open InternalPower
open CountableModels

namespace Certificate
variable {S : Structure.{1}} {C : Certificate S} {I : Type 1} {n : ℕ} {u : I → C.T}

def Coded (u : I → C.T) (ρ : I → Env C.M n) :=
  (∀ j, C.Maps u (fun i => (ρ i).bound j)) ∧ ∀ j, C.Maps u (fun i => (ρ i).free j)

theorem Coded.term {ρ : I → Env C.M n} (a : C.Coded u ρ) (t : Term n) :
    C.Maps u (fun i => t.eval (ρ i)) := by
  cases t with
  | bound i => exact a.1 i
  | free i => exact a.2 i

theorem Coded.push {ρ : I → Env C.M n} (a : C.Coded u ρ) :
    C.Coded (C.push u) (fun i => (ρ i.2).push i.1) := by
  refine ⟨fun j => ?_,fun j => (a.2 j).shift⟩
  cases j using Fin.cases with
  | zero => exact head u
  | succ j => exact (a.1 j).shift

theorem Maps.same {v w : I → C.T} (a : C.Maps u v) (b : C.Maps u w) :
    C.TestSet u (fun i => ∀ x : C.T, S.mem x.val (v i).val ↔ S.mem x.val (w i).val) := by
  exact (a.atomic b).2.1.congr fun i =>
    ⟨fun e x => by rw [e],fun p => C.ext.eq_of_same_members _ _ p⟩

theorem Maps.sub {v w : I → C.T} (a : C.Maps u v) (b : C.Maps u w) :
    C.TestSet u (fun i => ∀ x : C.T, S.mem x.val (v i).val → S.mem x.val (w i).val) :=
  (a.atomic b).2.2.congr fun i => ⟨fun s z t => s z.val t,fun p _ t =>
    p ⟨_,C.trans _ (v i).property _ t⟩ t⟩

def Represents (C : Certificate S) (φ : Formula 1 n) :=
  ∀ {I : Type 1} {u : I → C.T} {ρ : I → Env C.M n}, C.Coded u ρ →
    C.TestSet u (fun i => Formula.satisfies (ρ i) φ)

private theorem general {s : ℕ} (φ : Formula s n) (e : s = 1) :
    C.Represents (e ▸ φ : Formula 1 n) := by
  induction φ with
  | falsum =>
    subst_vars
    intro I u ρ _
    exact (TestSet.truth u).neg.congr fun _ => by simp [Formula.satisfies_falsum_iff]
  | truth =>
    subst_vars
    intro I u ρ _
    exact (TestSet.truth u).congr fun _ => (Formula.satisfies_truth_iff _).symm
  | mem x y =>
    subst_vars
    intro I u ρ a
    simp only [Formula.satisfies_mem_iff]
    exact ((a.term x).atomic (a.term y)).1
  | atom k h v =>
    subst_vars
    intro I u ρ a
    cases k with
    | extensionalEq =>
      simp only [Formula.satisfies_atom_extensionalEq_iff]
      exact (a.term _).same (a.term _)
    | subset =>
      simp only [Formula.satisfies_atom_subset_iff]
      exact (a.term _).sub (a.term _)
  | neg φ h =>
    subst_vars
    intro I u ρ a
    exact (h a).neg.congr fun _ => (Formula.satisfies_neg_iff _ _).symm
  | forallE φ h =>
    subst_vars
    intro I u ρ a
    exact (h a.push).all.congr fun i => (Formula.satisfies_forall_iff (ρ i) φ).symm
  | existsE φ h =>
    subst_vars
    intro I u ρ a
    exact (h a.push).ex.congr fun i => (Formula.satisfies_exists_iff (ρ i) φ).symm
  | conj φ ψ h k =>
    subst_vars
    intro I u ρ a
    exact ((h a).both (k a)).congr fun _ => (Formula.satisfies_conj_iff _ _ _).symm
  | disj φ ψ h k =>
    subst_vars
    intro I u ρ a
    exact ((h a).either (k a)).congr fun _ => (Formula.satisfies_disj_iff _ _ _).symm
  | imp φ ψ h k =>
    subst_vars
    intro I u ρ a
    exact ((h a).imp (k a)).congr fun _ => (Formula.satisfies_imp_iff _ _ _).symm
  | iff φ ψ h k =>
    subst_vars
    intro I u ρ a
    exact ((h a).iffE (k a)).congr fun _ => (Formula.satisfies_iff_iff _ _ _).symm

theorem represents (C : Certificate S) (φ : Formula 1 n) : C.Represents φ := general φ rfl

end Certificate
end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
