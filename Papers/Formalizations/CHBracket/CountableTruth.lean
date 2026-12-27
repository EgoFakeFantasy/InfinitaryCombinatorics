import Formalizations.CHBracket.CountableCollapse

/-!
# Tarski–Vaught for the countable collapse

Sentences have no free variables. It is enough to keep one default
value for free variables and close under all finite bound contexts.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey

variable {M : Structure.{1}} {n : ℕ}

namespace Fragment
variable (F : Fragment M)

abbrev out : F.T → F.result.model.Domain := F.val

theorem incl (x y : F.T) :
    (∀ z, F.result.model.mem z (F.out x) → F.result.model.mem z (F.out y)) ↔
    (∀ z, M.mem z (F.rep x) → M.mem z (F.rep y)) := by
  have surj : Function.Surjective F.out := F.onto
  rw [surj.forall]
  change (∀ t, F.col t ∈ F.col x → F.col t ∈ F.col y) ↔ _
  simp only [F.mem]
  refine ⟨fun h z p => ?_,fun h t => h (F.rep t)⟩
  by_contra bad
  obtain ⟨t,i,j⟩ := F.diff x y ⟨_,p,bad⟩
  exact j (h t i)

theorem same_members (x y : F.T) :
    (∀ z, F.result.model.mem z (F.out x) ↔ F.result.model.mem z (F.out y)) ↔
    (∀ z, M.mem z (F.rep x) ↔ M.mem z (F.rep y)) := by
  constructor
  · intro h z
    exact ⟨(F.incl x y).mp (fun i => (h i).mp) z,(F.incl y x).mp (fun i => (h i).mpr) z⟩
  intro h z
  exact ⟨(F.incl x y).mpr (fun i => (h i).mp) z,(F.incl y x).mpr (fun i => (h i).mpr) z⟩

def agrees (φ : Formula 1 n) : Prop :=
  ∀ (b : Fin n → F.T) (c : F.T), Formula.satisfies (assign F.out b c) φ ↔
    Formula.satisfies (assign F.rep b c) φ

theorem neg {φ : Formula 1 n} (h : F.agrees φ) : F.agrees (.neg φ) := by
  intro b c
  rw [Formula.satisfies_neg_iff,Formula.satisfies_neg_iff,h b c]

theorem ex {φ : Formula 1 (n+1)} (h : F.agrees φ) : F.agrees (.existsE φ) := by
  intro b c
  rw [Formula.satisfies_exists_iff,Formula.satisfies_exists_iff]
  have k (x : F.T) := h (Fin.cons x b) c
  simp only [assign_push] at k
  constructor
  · rintro ⟨x,u⟩
    obtain ⟨t,rfl⟩ := (show Function.Surjective F.out from F.onto) x
    exact ⟨_,(k t).mp u⟩
  intro g
  obtain ⟨t,u⟩ := F.fill φ b c g
  exact ⟨_,(k t).mpr u⟩

theorem univ {φ : Formula 1 (n+1)} (h : F.agrees φ) : F.agrees (.forallE φ) := by
  intro b c
  have k := F.neg (F.ex (F.neg h)) b c
  simpa only [Formula.satisfies_neg_iff,Formula.satisfies_exists_iff,not_exists,not_not,
    Formula.satisfies_forall_iff] using k

def read (b : Fin n → F.T) (c : F.T) : Term n → F.T
  | .bound i => b i
  | .free _ => c

theorem term {N : Structure.{1}} (f : F.T → N.Domain) (b : Fin n → F.T) (c : F.T)
    (x : Term n) : Definitional.Term.eval (assign f b c) x = f (F.read b c x) := by
  cases x <;> rfl

private theorem general {s : ℕ} (φ : Formula s n) (v : s = 1) :
    F.agrees (v ▸ φ : Formula 1 n) := by
  induction φ with
  | falsum => subst_vars;intro b c;simp only [Formula.satisfies_falsum_iff]
  | truth => subst_vars;intro b c;simp only [Formula.satisfies_truth_iff]
  | mem x y =>
    subst_vars
    intro b c
    simp only [Formula.satisfies_mem_iff,F.term]
    exact F.mem _ _
  | atom t h a =>
    subst_vars
    intro b c
    cases t with
    | extensionalEq =>
      simp only [Formula.satisfies_atom_extensionalEq_iff,F.term]
      exact F.same_members _ _
    | subset =>
      simp only [Formula.satisfies_atom_subset_iff,F.term]
      exact F.incl _ _
  | neg φ h => subst_vars; exact F.neg h
  | forallE φ h => subst_vars; exact F.univ h
  | existsE φ h => subst_vars; exact F.ex h
  | conj φ ψ h k =>
    subst_vars
    intro b c
    simp only [Formula.satisfies_conj_iff,h b c,k b c]
  | disj φ ψ h k =>
    subst_vars
    intro b c
    simp only [Formula.satisfies_disj_iff,h b c,k b c]
  | imp φ ψ h k =>
    subst_vars
    intro b c
    simp only [Formula.satisfies_imp_iff,h b c,k b c]
  | iff φ ψ h k =>
    subst_vars
    intro b c
    simp only [Formula.satisfies_iff_iff,h b c,k b c]

theorem holds (φ : Formula 1 n) : F.agrees φ := F.general φ rfl

theorem sentence (φ : Sentence) :
    F.result.model.SatisfiesSentence φ ↔ M.SatisfiesSentence φ := by
  let c := F.inh.some
  rw [Object.at_env φ (F.out c),Object.at_env φ (F.rep c)]
  have h := F.holds φ.formula Fin.elim0 c
  convert h using 2 <;> apply congrArg₂ Env.mk _ rfl <;> exact Subsingleton.elim _ _

theorem models {T : YesMetaZFC.SetTheory.Theory} (t : M.Models T) :
    F.result.model.Models T :=
  ⟨F.result.ext,fun s h => (F.sentence s).mpr (t.2 s h)⟩

end Fragment
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
