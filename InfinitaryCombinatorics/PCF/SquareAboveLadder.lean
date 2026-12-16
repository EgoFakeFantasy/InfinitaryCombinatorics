import InfinitaryCombinatorics.PCF.SquareTerminalCases

/-!
# All sufficiently late positive rows on a single higher ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

/-- Slot zero is the terminal value. Slot n+1 is the actual input
row of successor height a+n+1. -/
def aboveSlot (a n : ℕ) (_ : Point δ) : ℕ :=
  match n with
  | 0 => 0
  | m+1 => a+m+1

structure SquareAboveLadder (k : Point δ → Cardinal.{u}) (C : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (a : ℕ) (e : ℕ → Point δ)
    (c : ℕ → Cardinal.{u}) : Prop extends
    StationRowLadder k C i (fun _ _ => True) (aboveSlot a) e c where
  higher : τ < c 0
  cap : c 0 ≤ omegaSquareStep (k i)
  late : ∀ n, τ < c (n+1) ∧ c (n+1) ≤ c 0
  width : ∀ n, Represented (k i) (k i).ord.cof (c n) ∧ c n ≤ pseudopower (k i)

/-- The actual companion values, and not just their upper bounds,
can be kept when the terminal cap is low. -/
theorem CutLaw.square_above_ladder (hU : CutLaw C i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀)
    (hgap : ∀ j < i, omegaStep (k j) < k i)
    (hl : ¬ SquareTall k C i) (ha : AllRowsAbove k τ U) :
    ∃ a e c, SquareAboveLadder k C i τ a e c ∧
      ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (aboveSlot a n l) l) U)
        (length (c n)) := by
  obtain ⟨σ,hσ,ht,a,hb⟩ := ha
  have hle : σ ≤ omegaSquareStep (k i) := le_of_not_gt fun hx => hl ⟨σ,hx,U,hU,ht⟩
  choose q hq hq' hv using fun n => hb (a+n) (Nat.le_add_right a n)
  let β : ℕ → Cardinal.{u}
    | 0 => σ
    | n+1 => q n
  have hc (n) : β n ≤ omegaSquareStep (k i) := by
    cases n with
    | zero => exact hle
    | succ n => exact (hq' n).trans hle
  have ht' (n) : HasTrueCofinality (frame (fun l => horizontalRow k (aboveSlot a n l) l) U)
      (length (β n)) := by
    cases n with
    | zero => exact ht
    | succ n => exact hv n
  obtain ⟨e,c,p,hr,hrep⟩ := hU.square_representations
    (M := fun _ _ => True) h hi (fun _ => U.eventually_of_forall (fun _ => trivial)) ht' hgap
  have he : c = β := funext fun n => hr.exact_at (hc n)
  subst c
  exact ⟨a,e,β,⟨p,hσ,hle,fun n => ⟨hq n,hq' n⟩,hrep⟩,ht'⟩

end InfinitaryCombinatorics.PCF
