import InfinitaryCombinatorics.PCF.ObservedRowsCapture

/-!
# One observation set supporting every choice from the original response palettes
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
/-- The actual input to column n. All sites of E that have already
entered their own terminal generator for good are retained. -/
def observedHeights (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (E S : Set (Point δ)) (n : ℕ) := observedPalette k S (terminalFloor k G E n) n

/-- H is chosen independently of the future external cut. All allowed
responses at late heights, not only one selection, are nested on H. -/
structure ObserverAtlas (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E S H : Set (Point δ)) (d : ℕ) : Prop where
  observer : SelfRowCap k μ G S d
  sub : H ⊆ S
  stationary : PcfProject.Stationary H
  source : ∀ n > d, ObservedColumn k μ G S (terminalFloor k G E n) d n
  finite : ∀ n > d, (observedHeights k G E S n).Finite
  active : ∀ n > d, (observedHeights k G E S n).Nonempty
  lower : ∀ n > d, ∀ m ∈ observedHeights k G E S n, n ≤ m
  read : ∀ n > d, ∀ m ∈ observedHeights k G E S n, ∀ i ∈ H,
    TailRowLevel k (terminalFloor k G E n) i n m
  nested : ∀ n > d, ∀ m ∈ observedHeights k G E S n, ∀ i ∈ H,
    ∀ j ∈ H, j < i → (j,m+1) ∈ G (finStep (k i) (m+1))
  capture : ∃ t, ∀ n > d, ∀ j ∈ terminalFloor k G E n, t < j →
    CapturedByPeak k G H (observedHeights k G E S n) n j

theorem ObserverAtlas.grid (h : ObserverAtlas k μ G E S H d)
    (hs : ∀ r, p r ∈ observedHeights k G E S (d+r+1)) :
    PeakGeneratorGrid k μ G H p := by
  have hl (r : ℕ) : d < d+r+1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  refine ⟨h.stationary,h.observer.system,?_,?_,?_,?_⟩
  · exact fun r => (Nat.lt_succ_of_le (Nat.le_add_left r d)).trans_le
      (h.lower _ (hl r) _ (hs r))
  · exact fun j hj r => h.observer.plateau.tail j (h.sub hj) _
      ((hl r).le.trans (h.lower _ (hl r) _ (hs r)))
  · exact fun n τ ht ho => h.observer.plateau.rows n τ ht (ho.mono h.sub)
  exact fun i hi j hj hji r => h.nested _ (hl r) _ (hs r) i hi j hj hji

end InfinitaryCombinatorics.PCF
