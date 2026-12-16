import InfinitaryCombinatorics.PCF.TriangleRead

/-!
# Simultaneous moving obstructions with an arbitrary prescribed original marginal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

/-- All moving tests on one proper two-coordinate law. No intersection
of the tests is taken. The row index can be any function of the cut,
but it cannot also depend on the original coordinate. -/
structure MovingTriangle (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (a : ℕ) (V : Ideal (Point δ)) (L : Ideal (Point δ × Point δ)) : Prop where
  proper : L.IsProper
  source : L.pushforward Prod.snd = V
  tail : ∀ g : Point δ → Point δ,
    L.Eventually fun x => x.2 ∈ E ∧ x.2 < x.1 ∧ (g x.1 < x.1 → g x.1 < x.2)
  terminal : ∀ b : Point δ → Cardinal.{u}, (∀ i, b i ≤ omegaStep (omegaStep (k i))) →
    L.Eventually fun x => (x.2,0) ∉ G (b x.1)
  pure : ∀ r : Point δ → ℕ, (∀ i, a ≤ r i) →
    ∀ b : Point δ → Cardinal.{u}, (∀ i, b i < finStep (omegaStep (k i)) (r i+1)) →
      L.Eventually fun x => (x.2,r x.1+1) ∉ G (b x.1)

theorem MovingTriangle.preserves {L : Ideal (Point δ × Point δ)}
    (w : MovingTriangle k G E a V L) (hu : ℵ₀ < δ) (h : ClubReading b) :
    HasTrueCofinality (frame (b ∘ Prod.snd) L) (length τ) ↔
      HasTrueCofinality (frame b V) (length τ) := by
  rw [h.pair hu w.proper,w.source]

end InfinitaryCombinatorics.PCF
