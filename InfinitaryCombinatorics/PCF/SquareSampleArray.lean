import InfinitaryCombinatorics.PCF.SquareLabelCode

/-!
# One auxiliary array protecting every possible inner square label
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

/-- Slot zero is the original terminal product. Positive slots are
auxiliary coordinates, not the original positive input rows. -/
noncomputable def squareSample (k : Point δ → Cardinal.{u}) (x : Point δ × ℕ) : Cardinal.{u} :=
  match x.2 with
  | 0 => horizontalRow k 0 x.1
  | n+1 => squareCode (k x.1) n

theorem squareSample_regular (h : ∀ j, ℵ₀ ≤ k j) (x : Point δ × ℕ) :
    (squareSample k x).IsRegular := by
  rcases x with ⟨j,_|n⟩
  · exact rowArray_regular h (j,0)
  exact squareCode_regular (h j) n

theorem squareSample_progressive (h : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (x : Point δ × ℕ) : #(Point δ × ℕ) < squareSample k x := by
  have hb : #(Point δ × ℕ) ≤ k x.1 := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
    exact (mul_le_mul' (hp _).le (h _)).trans_eq (mul_eq_self (h _))
  rcases x with ⟨j,_|n⟩
  · exact hb.trans_lt (base_lt_horizontalRow k 0 j)
  exact hb.trans_lt (squareCode_span _ n).1

/-- A high reading is a genuine tail reading of the original
product. It is not asserted to be illegal. -/
def SquareTall (k : Point δ → Cardinal.{u}) (C : Set (Point δ)) (i : Point δ) : Prop :=
  ∃ τ, omegaSquareStep (k i) < τ ∧ AtTail (horizontalRow k 0) C i τ

theorem squareSample_hit (h : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (squareSample k) G)
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    U.Eventually fun j => (j,0) ∈ G τ := by
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular h (j,0)
  have hp' (j) := (hp j).trans (base_lt_horizontalRow k 0 j)
  have hg := (hG.generates τ).comap (fun j => (j,0)) (squareSample_regular h) hp'
  exact (hu.small_or_compl_small _).resolve_left (ultra_generator hr hp' hg hu ht)

end InfinitaryCombinatorics.PCF
