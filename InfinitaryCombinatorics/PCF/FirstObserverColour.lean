import InfinitaryCombinatorics.PCF.ObserverEnvelopeTower

/-!
# The first observer colour available to an actual input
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
/-- A gate is above the original input station. It need not be the
first station of its colour witnessing generator membership. -/
def observerGate (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (H : Set (Point δ)) (n m : ℕ) (j : Point δ) :=
  ∃ l ∈ H, j < l ∧ (j,n+1) ∈ G (finStep (k l) (m+1))

def observerCell (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (E S H : Set (Point δ)) (n m : ℕ) : Set (Point δ) :=
  {j ∈ terminalFloor k G E n | observerGate k G H n m j ∧
    ∀ q ∈ observedHeights k G E S n, observerGate k G H n q j → m ≤ q}

theorem ObserverAtlas.cover_cells (h : ObserverAtlas k μ G E S H d) :
    ∃ t, ∀ n > d, ∀ j ∈ terminalFloor k G E n, t < j →
      ∃ m ∈ observedHeights k G E S n, j ∈ observerCell k G E S H n m := by
  classical
  obtain ⟨t,ht⟩ := h.capture
  refine ⟨t,?_⟩
  intro n hn j hj htj
  have he : ∃ m, m ∈ observedHeights k G E S n ∧ observerGate k G H n m j :=
    ht n hn j hj htj
  exact ⟨_,(Nat.find_spec he).1,hj,(Nat.find_spec he).2,
    fun _ hq hg => Nat.find_min' he ⟨hq,hg⟩⟩

end InfinitaryCombinatorics.PCF
