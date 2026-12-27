import Formalizations.CHBracket.HereditaryTheory
import Mathlib.Tactic.DeriveCountable

/-!
# Countability of the project language

Terms, both derived binary atoms and arbitrary binder depths are included.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection

private theorem term_count (n : ℕ) : Countable (Term n) := by
  let tag : Term n → Fin n ⊕ ℕ
    | .bound i => .inl i
    | .free i => .inr i
  have h : Function.Injective tag := by
    intro a b h
    cases a <;> cases b <;> simp_all [tag]
  exact h.countable

private theorem vec_count (n : ℕ) : Countable (Definitional.TermVector 2 n) := by
  let := term_count n
  let code := fun v : Definitional.TermVector 2 n => v.terms.toList
  have h : Function.Injective code := by
    rintro ⟨⟨a⟩,ha⟩ ⟨⟨b⟩,hb⟩ h
    obtain rfl : a = b := h
    rfl
  exact h.countable

private abbrev Basic (n : ℕ) :=
  Unit ⊕ Unit ⊕ (Term n × Term n) ⊕ (Bool × Definitional.TermVector 2 n)

private def readBasic (n : ℕ) : Basic n → Formula 1 n
  | .inl _ => .falsum
  | .inr (.inl _) => .truth
  | .inr (.inr (.inl (a,b))) => .mem a b
  | .inr (.inr (.inr (false,v))) => .atom CoreAtom.extensionalEq (by decide) v
  | .inr (.inr (.inr (true,v))) => .atom CoreAtom.subset (by decide) v

private theorem catalogue (n : ℕ) : ∃ g : ℕ → Basic n, Function.Surjective g := by
  let := term_count n
  let := vec_count n
  obtain ⟨f,h⟩ := Countable.exists_injective_nat (Basic n)
  exact ⟨Function.invFun f, (Function.leftInverse_invFun h).surjective⟩

private inductive Script where
  | basic : ℕ → Script
  | neg : Script → Script
  | conj : Script → Script → Script
  | disj : Script → Script → Script
  | imp : Script → Script → Script
  | iff : Script → Script → Script
  | forallE : Script → Script
  | existsE : Script → Script
  deriving Countable

private def read (n : ℕ) : Script → Formula 1 n
  | .basic i => readBasic n ((catalogue n).choose i)
  | .neg f => .neg (read n f)
  | .conj f g => .conj (read n f) (read n g)
  | .disj f g => .disj (read n f) (read n g)
  | .imp f g => .imp (read n f) (read n g)
  | .iff f g => .iff (read n f) (read n g)
  | .forallE f => .forallE (read (n+1) f)
  | .existsE f => .existsE (read (n+1) f)

private theorem leaf {n : ℕ} (b : Basic n) : ∃ s, read n s = readBasic n b := by
  obtain ⟨i,rfl⟩ := (catalogue n).choose_spec b
  exact ⟨.basic i,rfl⟩

private theorem covers {n st : ℕ} (f : Formula st n) (h : st = 1) : ∃ s, read n s = (h ▸ f : Formula 1 n) := by
  induction f with
  | falsum => subst_vars; exact leaf (.inl ())
  | truth => subst_vars; exact leaf (.inr (.inl ()))
  | mem x y => subst_vars; exact leaf (.inr (.inr (.inl (x,y))))
  | atom a ha v =>
    subst_vars
    cases a with
    | extensionalEq => exact leaf (.inr (.inr (.inr (false,v))))
    | subset => exact leaf (.inr (.inr (.inr (true,v))))
  | neg f ih =>
    subst_vars
    obtain ⟨s,rfl⟩ := ih
    exact ⟨.neg s, rfl⟩
  | conj f g ih jh =>
    subst_vars
    obtain ⟨s,rfl⟩ := ih
    obtain ⟨t,rfl⟩ := jh
    exact ⟨.conj s t, rfl⟩
  | disj f g ih jh =>
    subst_vars
    obtain ⟨s,rfl⟩ := ih
    obtain ⟨t,rfl⟩ := jh
    exact ⟨.disj s t, rfl⟩
  | imp f g ih jh =>
    subst_vars
    obtain ⟨s,rfl⟩ := ih
    obtain ⟨t,rfl⟩ := jh
    exact ⟨.imp s t, rfl⟩
  | iff f g ih jh =>
    subst_vars
    obtain ⟨s,rfl⟩ := ih
    obtain ⟨t,rfl⟩ := jh
    exact ⟨.iff s t, rfl⟩
  | forallE f ih =>
    subst_vars
    obtain ⟨s,rfl⟩ := ih
    exact ⟨.forallE s, rfl⟩
  | existsE f ih =>
    subst_vars
    obtain ⟨s,rfl⟩ := ih
    exact ⟨.existsE s, rfl⟩


theorem formula_count (n : ℕ) : Countable (Formula 1 n) :=
  Function.Surjective.countable (f := read n) (fun f => covers f rfl)

end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
