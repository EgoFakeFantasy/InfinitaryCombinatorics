import Formalizations.CHBracket.NormalImage

/-!
# The elementary submodel criterion

The source is an arbitrary subset of a transitive universe. Closure
under witnesses for formulas handles quantifiers. Difference witnesses
handle the subset and extensional equality atoms of YesMetaZFC.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

variable {V : World} {n : ℕ}

structure Candidate (V : World) where
  X : Z
  inh : Nonempty ↥X
  sub : X ⊆ V.U
  diff : ∀ a ∈ X, ∀ b ∈ X, ¬ a ⊆ b → ∃ z ∈ X, z ∈ a ∧ z ∉ b
  fill : ∀ {m : ℕ} (φ : Formula 1 (m+1)) (η : Env V.M m),
    (∀ i, (η.bound i).val ∈ X) → (∀ i, (η.free i).val ∈ X) →
    (∃ z, Formula.satisfies (η.push z) φ) →
    ∃ z : V.M.Domain, z.val ∈ X ∧ Formula.satisfies (η.push z) φ

namespace Candidate
variable (C : Candidate V)

abbrev model := structureOn C.X C.inh

def f (x : C.model.Domain) : V.M.Domain := ⟨_,C.sub x.property⟩

def transport (ρ : Env C.model n) : Env V.M n := ⟨C.f ∘ ρ.bound,C.f ∘ ρ.free⟩

theorem term (ρ : Env C.model n) (t : Term n) :
    Definitional.Term.eval (C.transport ρ) t = C.f (Definitional.Term.eval ρ t) := by
  cases t <;> rfl

theorem push (ρ : Env C.model n) (x : C.model.Domain) :
    C.transport (ρ.push x) = (C.transport ρ).push (C.f x) := by
  apply congrArg₂ (@Env.mk V.M _)
  · funext i
    cases i using Fin.cases <;> rfl
  rfl

theorem subset (a b : C.model.Domain) :
    (∀ x, C.model.mem x a → C.model.mem x b) ↔ a.val ⊆ b.val := by
  refine ⟨fun h => ?_,fun h _ t => h t⟩
  by_contra n
  obtain ⟨z,u,v,w⟩ := C.diff _ a.property _ b.property n
  exact w (h ⟨z,u⟩ v)

theorem incl (a b : C.model.Domain) :
    (∀ x, C.model.mem x a → C.model.mem x b) ↔
      ∀ y, V.M.mem y (C.f a) → V.M.mem y (C.f b) := by
  rw [C.subset]
  exact ⟨fun h _ t => h t,fun h _ t => h ⟨_,World.down (C.f a).property t⟩ t⟩

theorem same (a b : C.model.Domain) :
    (∀ x, C.model.mem x a ↔ C.model.mem x b) ↔
      ∀ y, V.M.mem y (C.f a) ↔ V.M.mem y (C.f b) := by
  exact ⟨fun s z => ⟨(C.incl a b).mp (fun t => (s t).mp) z,(C.incl b a).mp (fun t => (s t).mpr) z⟩,
    fun s z => ⟨(C.incl a b).mpr (fun t => (s t).mp) z,(C.incl b a).mpr (fun t => (s t).mpr) z⟩⟩

theorem extensional : Extensional C.model := by
  constructor
  intro a b e
  exact Subtype.ext (congrArg (fun x : V.M.Domain => x.val)
    (V.theory.1.eq_of_same_members (C.f a) (C.f b) ((C.same a b).mp e)))

def agrees (φ : Formula 1 n) : Prop :=
  ∀ ρ : Env C.model n, Formula.satisfies ρ φ ↔ Formula.satisfies (C.transport ρ) φ

theorem ex {φ : Formula 1 (n+1)} (h : C.agrees φ) : C.agrees (.existsE φ) := by
  intro ρ
  rw [Formula.satisfies_exists_iff,Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨x,t⟩
    exact ⟨C.f x,by rw [← C.push]; exact (h _).mp t⟩
  intro t
  obtain ⟨y,m,e⟩ := C.fill φ (C.transport ρ) (fun i => (ρ.bound i).property)
    (fun i => (ρ.free i).property) t
  refine ⟨⟨y.val,m⟩,(h _).mpr ?_⟩
  exact (congrArg (fun η => Formula.satisfies η φ) (C.push ρ ⟨y.val,m⟩)).mpr e

theorem univ {φ : Formula 1 (n+1)} (h : C.agrees φ) : C.agrees (.forallE φ) := by
  have u : C.agrees (.neg φ) := by
    intro ρ
    simp only [Formula.satisfies_neg_iff,h ρ]
  intro ρ
  simpa only [Formula.satisfies_neg_iff,Formula.satisfies_exists_iff,
    not_exists,not_not,Formula.satisfies_forall_iff] using not_congr (C.ex u ρ)

end Candidate

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
