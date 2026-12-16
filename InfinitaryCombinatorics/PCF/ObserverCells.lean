import InfinitaryCombinatorics.PCF.FirstObserverColour

/-!
# An intrinsic finite partition of the eligible row after a bounded part
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
theorem observerCell_unique (hm : m ∈ observedHeights k G E S n)
    (hq : q ∈ observedHeights k G E S n)
    (hj : j ∈ observerCell k G E S H n m) (hj' : j ∈ observerCell k G E S H n q) :
    m = q :=
  le_antisymm (hj.2.2 q hq hj'.2.1) (hj'.2.2 m hm hj.2.1)

theorem observerCell_disjoint (hm : m ∈ observedHeights k G E S n)
    (hq : q ∈ observedHeights k G E S n) (hne : m ≠ q) (H : Set (Point δ)) :
    Disjoint (observerCell k G E S H n m) (observerCell k G E S H n q) :=
  Set.disjoint_left.mpr fun _ hj hj' => hne (observerCell_unique hm hq hj hj')

/-- A common cut has closed all the countably many gates, including
gates in non-minimal colours. -/
def GatesBelow (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (H : Set (Point δ)) (i : Point δ) : Prop :=
  ∀ n m : ℕ, ∀ j < i, observerGate k G H n m j →
    ∃ l ∈ H, l < i ∧ (j,n+1) ∈ G (finStep (k l) (m+1))

end InfinitaryCombinatorics.PCF
