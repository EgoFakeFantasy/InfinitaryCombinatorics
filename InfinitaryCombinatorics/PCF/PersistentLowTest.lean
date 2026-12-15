import InfinitaryCombinatorics.PCF.AnchorValueEscape

/-!
# One recorded value somewhere in each large rectangle, or one clean rectangle
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
def RectangleHit (s : Point δ → ULift.{u} ℕ → Cardinal.{u})
    (A : Set (Point δ)) (Z : Set ℕ) (ν : Cardinal.{u}) : Prop :=
  ∃ j ∈ A, HeightHit (s j) Z ν

/-- On no cofinal thinning is there a large family of anchors simultaneously
free of all lower values. No uniformity of witnesses inside the rectangle. -/
def PersistentLows (s : Point δ → ULift.{u} ℕ → Cardinal.{u})
    (U : Ideal (Point δ)) (τ : Cardinal.{u}) (Z : Set ℕ) : Prop :=
  ∀ Y ⊆ Z, IsCofinal Y → ∀ A, U.Eventually A → ∃ ν < τ, RectangleHit s A Y ν

def StableInner (k : Point δ → Cardinal.{u}) (τ : Cardinal.{u}) (Z : Set ℕ)
    (W : Ideal (Point δ)) (a : ULift.{u} ℕ → Cardinal.{u}) : Prop :=
  HasTrueCofinality (frame (horizontalRow k 0) W) (length τ) ∧
  SpectralTrace a (heightFr Z) τ τ ∧
  ∀ L : Ideal (ULift.{u} ℕ), L.IsUltrafilterDual → (heightFr Z).Le L →
    SameInnerOrder k τ W L a

theorem StableInner.rigid (h : StableInner k τ Z W a)
    (hy : Y ⊆ Z) (hv : HeightHit a Y ν) : ν = τ :=
  (hv.sub hy).eq_of_trace h.2.1

end InfinitaryCombinatorics.PCF
