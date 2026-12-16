import InfinitaryCombinatorics.Forcing.Boolean.Names
import YesMetaZFC.SetTheory.Definitional.Project.Derivation

/-! Interpret the original Project syntax. The two environments distinguish
de Bruijn slots and named variables. A binder changes only the former. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC.SetTheory Definitional.Project
universe u

variable {B : Type u} [CompleteBooleanAlgebra B] {n s : Nat}

structure Assignment (B : Type u) (n : Nat) where
  bound : Fin n → Name B
  free : FreeVarId → Name B

def Assignment.push (ρ : Assignment B n) (x : Name B) : Assignment B (n + 1) :=
  ⟨Fin.cases x ρ.bound, ρ.free⟩

def term (ρ : Assignment B n) : Term n → Name B
  | .bound i => ρ.bound i
  | .free i => ρ.free i

/-- Expand the subset atom exactly as in Project.fo_formula. -/
def value : {n : Nat} → Assignment B n → Formula s n → B
  | _, _, .falsum => ⊥
  | _, _, .truth => ⊤
  | _, ρ, .mem x y => Name.mem (term ρ x) (term ρ y)
  | _, ρ, .atom .extensionalEq _ args => Name.eqv (term ρ (args 0)) (term ρ (args 1))
  | _, ρ, .atom .subset _ args =>
      ⨅ x, Name.mem x (term ρ (args 0)) ⇨ Name.mem x (term ρ (args 1))
  | _, ρ, .neg p => (value ρ p)ᶜ
  | _, ρ, .conj p q => value ρ p ⊓ value ρ q
  | _, ρ, .disj p q => value ρ p ⊔ value ρ q
  | _, ρ, .imp p q => value ρ p ⇨ value ρ q
  | _, ρ, .iff p q => (value ρ p ⇨ value ρ q) ⊓ (value ρ q ⇨ value ρ p)
  | _, ρ, .forallE p => ⨅ x, value (ρ.push x) p
  | _, ρ, .existsE p => ⨆ x, value (ρ.push x) p

/-- Agreement at a condition, including under all subsequent binders. -/
def Agree (b : B) (ρ σ : Assignment B n) : Prop :=
  (∀ i, b ≤ Name.eqv (ρ.bound i) (σ.bound i)) ∧
  ∀ i, b ≤ Name.eqv (ρ.free i) (σ.free i)

variable {b : B} {ρ σ : Assignment B n}

theorem Agree.push (h : Agree b ρ σ) (x : Name B) :
    Agree b (ρ.push x) (σ.push x) := by
  refine ⟨?_, h.2⟩
  intro i
  cases i using Fin.cases with
  | zero => exact le_top.trans_eq (Name.refl x).symm
  | succ i => exact h.1 i

theorem Agree.swap (h : Agree b ρ σ) : Agree b σ ρ :=
  ⟨fun i => (h.1 i).trans_eq (Name.symm _ _), fun i => (h.2 i).trans_eq (Name.symm _ _)⟩

theorem Agree.term (h : Agree b ρ σ) (x : Term n) :
    b ≤ Name.eqv (term ρ x) (term σ x) := by
  cases x with
  | bound i => exact h.1 i
  | free i => exact h.2 i

end InfinitaryCombinatorics.Forcing.Boolean
