import InfinitaryCombinatorics.PCF.SharedCutFlattening

/-!
# Readout of an arbitrary first-block height law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ χ τ ν : Cardinal.{u}} {I A : Type u} {K : Ideal I}
  {u₀ : A → Cardinal.{u}} {B : Cardinal.{u} → Set A} {d : ℕ → A}
  {p p' : I → A} {r : I → ℕ} {n m : ℕ}

/-- Every label in the first block occurs as a distinguished coordinate.
No relation to an older smooth system is assumed. -/
structure FloorMatrix (χ : Cardinal.{u}) (u₀ : A → Cardinal.{u})
    (B : Cardinal.{u} → Set A) (d : ℕ → A) : Prop where
  singular : χ.IsSingular
  vertical : pseudopower (omegaStep χ) = Order.succ (omegaStep χ)
  regular : ∀ x, (u₀ x).IsRegular
  prog : ∀ x, #A < u₀ x
  system : JechSystem u₀ B
  mark : ∀ n, u₀ (d n) = finStep χ (n+1)

/-- The classification is for proper laws, not just ultrafilters.
A height oscillating between two fixed values need not give a
true cofinality. -/
def FloorReading (χ : Cardinal.{u}) (K : Ideal I) (r : I → ℕ)
    (τ : Cardinal.{u}) : Prop :=
  (∃ n, K.Eventually (fun x => r x = n) ∧ τ = finStep χ (n+1)) ∨
  (HeightDiverges K r ∧ τ = Order.succ (omegaStep χ))

def FloorPass (χ : Cardinal.{u}) (B : Cardinal.{u} → Set A) (n : ℕ) (y : A) : Prop :=
  y ∈ B (finStep χ (n+1)) ∧ ∀ q < n, y ∉ B (finStep χ (q+1))

structure FloorVisit (χ : Cardinal.{u}) (u₀ : A → Cardinal.{u})
    (B : Cardinal.{u} → Set A) (K : Ideal I) (r : I → ℕ) (p : I → A) : Prop where
  proper : K.IsProper
  small : ∀ y, #I < u₀ y
  large : ∀ ρ < χ, K.Eventually fun x => ρ < u₀ (p x)
  pass : K.Eventually fun x => FloorPass χ B (r x) (p x)

end InfinitaryCombinatorics.PCF
