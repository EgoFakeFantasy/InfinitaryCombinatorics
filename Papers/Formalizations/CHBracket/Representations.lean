import Formalizations.CHBracket.SyntaxSize

/-!
# Representatives in a restricted ultrapower

The same pointwise Skolem functions will work for the constant and
the variable representatives. A difference witness also detects failure
of either of the two inclusions in an extensional equality.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection
variable {κ : Cardinal.{0}} {m : MeasureAt κ} {n : ℕ}

abbrev ground (l : ℵ₀ ≤ κ) : Node κ := ⟨∅,light_empty l⟩

def selectNode (l : ℵ₀ ≤ κ) (P : Node κ → Prop) : Node κ :=
  if h : ∃ x, P x then h.choose else ground l

theorem selected (l : ℵ₀ ≤ κ) {P : Node κ → Prop} (h : ∃ x, P x) :
    P (selectNode l P) := by
  rw [selectNode,dite_eq_left h]
  exact h.choose_spec

def diff (l : ℵ₀ ≤ κ) (a b : Node κ) :=
  selectNode l (fun x => E x a ∧ ¬ E x b)

theorem diff_spec (l : ℵ₀ ≤ κ) {a b : Node κ} (h : ¬ a.val ⊆ b.val) :
    E (diff l a b) a ∧ ¬ E (diff l a b) b := by
  refine selected l (P := fun x => E x a ∧ ¬ E x b) ?_
  by_contra neg
  exact h (fun z h => by
    by_contra bad
    exact neg ⟨node a ⟨z,h⟩,h,bad⟩)

def pick (l : ℵ₀ ≤ κ) (φ : Formula 1 (n+1)) (b : Fin n → Node κ) (f : ℕ → Node κ) :=
  selectNode l (fun x => Formula.satisfies ((⟨b,f⟩ : Env (ambient l) n).push x) φ)

structure Frame (m : MeasureAt κ) where
  T : Type 1
  model : Structure.{1}
  out : T → model.Domain
  onto : Function.Surjective out
  run : T → Stage κ → Node κ
  mem : ∀ a b, model.mem (out a) (out b) ↔ ∀ᶠ i in m.U, E (run a i) (run b i)
  separate : ∀ a b, ∃ z, ∀ i, run z i = diff m.unc.le (run a i) (run b i)
  skolem : ∀ {n : ℕ} (φ : Formula 1 (n+1)) (b : Fin n → T) (f : ℕ → T),
    ∃ z, ∀ i, run z i =
      pick m.unc.le φ (fun k => run (b k) i) (fun k => run (f k) i)

theorem holds {P : Prop} {Q : Stage κ → Prop} (a : P ↔ ∀ᶠ i in m.U, Q i) :
    ∀ᶠ i in m.U, P ↔ Q i := by
  rcases m.dichotomy Q with h|h
  · exact h.mono fun _ e => iff_of_true (a.mpr h) e
  have p : ¬ P := fun z => by
    obtain ⟨i,q,nq⟩ := ((a.mp z).and h).exists
    exact nq q
  exact h.mono fun _ e => iff_of_false p e

namespace Frame
variable (R : Frame m)

theorem subset (a b : R.T) :
    (∀ z, R.model.mem z (R.out a) → R.model.mem z (R.out b)) ↔
      ∀ᶠ i in m.U, (R.run a i).val ⊆ (R.run b i).val := by
  constructor
  · intro h
    rcases m.dichotomy (fun i => (R.run a i).val ⊆ (R.run b i).val) with e|e
    · exact e
    obtain ⟨z,hz⟩ := R.separate a b
    have f := e.mono fun i hi => show E (R.run z i) (R.run a i) ∧ ¬ E (R.run z i) (R.run b i) by
      rw [hz]
      exact diff_spec _ hi
    have u := (R.mem z a).mpr (f.mono fun _ h => h.1)
    obtain ⟨_,⟨_,bad⟩,t⟩ := (f.and ((R.mem z b).mp (h _ u))).exists
    exact (bad t).elim
  intro h x hx
  obtain ⟨z,rfl⟩ := R.onto x
  exact (R.mem z b).mpr ((h.and ((R.mem z a).mp hx)).mono fun _ p => p.1 p.2)

theorem incl (a b : R.T) : ∀ᶠ i in m.U,
    (∀ z, R.model.mem z (R.out a) → R.model.mem z (R.out b)) ↔
      ∀ z : Node κ, E z (R.run a i) → E z (R.run b i) := by
  refine (holds (R.subset a b)).mono fun i hi => hi.trans ?_
  exact ⟨fun h _ e => h e,fun h z e => h (node (R.run a i) ⟨z,e⟩) e⟩

theorem same (a b : R.T) : ∀ᶠ i in m.U,
    (∀ z, R.model.mem z (R.out a) ↔ R.model.mem z (R.out b)) ↔
      ∀ z : Node κ, E z (R.run a i) ↔ E z (R.run b i) := by
  refine ((R.incl a b).and (R.incl b a)).mono fun i ⟨h,k⟩ => ?_
  exact ⟨fun s z => ⟨h.mp (fun t => (s t).mp) z,k.mp (fun t => (s t).mpr) z⟩,
    fun s z => ⟨h.mpr (fun t => (s t).mp) z,k.mpr (fun t => (s t).mpr) z⟩⟩

end Frame
end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
