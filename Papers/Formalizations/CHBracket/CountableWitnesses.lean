import Formalizations.CHBracket.CountableTruth

/-!
# Countably many uniform Skolem operations

A choice of witnesses at Boolean value one works simultaneously in every
quotient. The same closure construction works for the ground universe.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey

variable {M : Structure.{1}} {T W : Type 1} {n : ℕ}

abbrev Choices (T : Type 1) :=
  ∀ {n : ℕ}, Formula 1 (n+1) → (Fin n → T) → T → T

def Correct (f : T → M.Domain) (p : Choices T) : Prop :=
  ∀ {n} (φ : Formula 1 (n+1)) (b : Fin n → T) (c : T),
    (∃ z, Formula.satisfies ((assign f b c).push z) φ) →
      Formula.satisfies ((assign f b c).push (f (p φ b c))) φ

def Stable (p : Choices T) (s : Set T) : Prop :=
  ∀ {n} (φ : Formula 1 (n+1)) (b : Fin n → T),
    (∀ i, b i ∈ s) → ∀ c, c ∈ s → p φ b c ∈ s

theorem stable (p : Choices T) (e : T ↪ W) :
    ∀ᶠ s in clubs W, Stable p (e ⁻¹' s) := by
  apply clubs.all
  intro n
  have := Reflection.formula_count (n+1)
  apply clubs.all
  intro φ
  apply clubs.tuple e
  intro b
  exact clubs.each e (p := fun c s => e (p φ b c) ∈ s) fun _ => clubs.has _

def distinguish : Formula 1 3 :=
  .conj (.mem (.bound 0) (.bound 1)) (.neg (.mem (.bound 0) (.bound 2)))

theorem distinguishes (f : T → M.Domain) (x y : T) (z : M.Domain) :
    Formula.satisfies ((assign f ![x,y] x).push z) distinguish ↔
      M.mem z (f x) ∧ ¬ M.mem z (f y) := by
  rw [distinguish,Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_mem_iff]
  rfl

def restrict (f : T → M.Domain) (ext : Extensional M) {p : Choices T} (valid : Correct f p)
    {s : Set T} (size : s.Countable) (inh : s.Nonempty) (h : Stable p s)
    (wf : WellFounded (fun x y : s => M.mem (f x) (f y))) : Fragment M where
  T := s
  size := size.to_subtype
  inh := inh.to_subtype
  rep := fun t => f t
  ext := ext
  wf := wf
  diff := by
    rintro x y ⟨z,t⟩
    have mem : ∀ i, ![x.val,y.val] i ∈ s := by
      intro i
      fin_cases i
      · exact x.property
      · exact y.property
    exact ⟨⟨_,h distinguish _ mem x.val x.property⟩,(distinguishes f x.val y.val _).mp
      (valid distinguish _ _ ⟨z,(distinguishes _ _ _ _).mpr t⟩)⟩
  fill := by
    intro n φ b c g
    exact ⟨⟨_,h φ (fun i => (b i).val) (fun i => (b i).property) c.val c.property⟩,
      valid φ _ _ g⟩

open InfinitaryCombinatorics.Forcing.Boolean
variable {A : Type} [CompleteBooleanAlgebra A]

def names (A : Type) [CompleteBooleanAlgebra A] : Choices (Name A) := fun {_} φ b c =>
  let ρ : Assignment A _ := ⟨b,fun _ => c⟩
  (maximum (fun x => value (ρ.push x) φ) (body_congr ρ φ)).choose

theorem names_correct (U : Point A) : Correct U.proj (names A) := by
  intro n φ b c h
  let ρ : Assignment A n := ⟨b,fun _ => c⟩
  have t : U.holds (value ρ (.existsE φ)) :=
    (U.truth _ _).mp ((Formula.satisfies_exists_iff _ _).mpr h)
  have e := (maximum (fun x => value (ρ.push x) φ) (body_congr ρ φ)).choose_spec
  change Formula.satisfies ((U.env ρ).push _) φ
  rw [← U.env_push,U.truth]
  exact U.mono t e.symm.le

end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
