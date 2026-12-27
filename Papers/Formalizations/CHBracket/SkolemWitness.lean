import Formalizations.CHBracket.Representations

/-!
# Pointwise witnesses for a restricted Łoś theorem
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection
variable {κ : Cardinal.{0}} {m : MeasureAt κ} {n : ℕ}
namespace Frame
variable (R : Frame m)

def target (b : Fin n → R.T) (f : ℕ → R.T) : Env R.model n :=
  ⟨fun k => R.out (b k),fun k => R.out (f k)⟩

def source (b : Fin n → R.T) (f : ℕ → R.T) (i : Stage κ) : Env (ambient m.unc.le) n :=
  ⟨fun k => R.run (b k) i,fun k => R.run (f k) i⟩

def agrees (φ : Formula 1 n) : Prop :=
  ∀ (b : Fin n → R.T) (f : ℕ → R.T), ∀ᶠ i in m.U,
    Formula.satisfies (R.target b f) φ ↔ Formula.satisfies (R.source b f i) φ

variable {R}

theorem neg {φ : Formula 1 n} (h : R.agrees φ) : R.agrees (.neg φ) := by
  intro b f
  simp only [Formula.satisfies_neg_iff]
  exact (h b f).mono fun _ a => not_congr a

variable (R)

theorem push (b : Fin n → R.T) (f : ℕ → R.T) (z : R.T) :
    R.target (Fin.cons z b) f = (R.target b f).push (R.out z) := by
  unfold target Env.push
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

theorem entry_push (b : Fin n → R.T) (f : ℕ → R.T) (z : R.T) (i : Stage κ) :
    R.source (Fin.cons z b) f i = (R.source b f i).push (R.run z i) := by
  unfold source Env.push
  congr 1
  funext k
  cases k using Fin.cases <;> rfl

variable {R}

theorem existsE {φ : Formula 1 (n+1)} (h : R.agrees φ) : R.agrees (.existsE φ) := by
  intro b f
  simp only [Formula.satisfies_exists_iff]
  have step (z : R.T) := h (Fin.cons z b) f
  simp only [push,entry_push] at step
  by_cases p : ∃ x, Formula.satisfies ((R.target b f).push x) φ
  · obtain ⟨x,hx⟩ := p
    obtain ⟨z,rfl⟩ := R.onto x
    exact (step z).mono fun _ a => iff_of_true ⟨_,hx⟩ ⟨_,a.mp hx⟩
  obtain ⟨z,hz⟩ := R.skolem φ b f
  refine (step z).mono fun i a => iff_of_false p fun h => p ⟨_,a.mpr ?_⟩
  rw [hz]
  exact selected m.unc.le (P := fun x => Formula.satisfies ((R.source b f i).push x) φ) h

theorem forallE {φ : Formula 1 (n+1)} (h : R.agrees φ) : R.agrees (.forallE φ) := by
  intro b f
  have t := neg (existsE (neg h)) b f
  simpa only [Formula.satisfies_neg_iff,Formula.satisfies_exists_iff,
    not_exists,not_not,Formula.satisfies_forall_iff] using t

end Frame
end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
