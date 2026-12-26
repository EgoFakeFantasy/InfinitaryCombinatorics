import InfinitaryCombinatorics.Partitions.BracketPairs
import InfinitaryCombinatorics.Partitions.Sierpinski

/-!
# The square-bracket question at the second uncountable cardinal

The carrier of the colours is the actual ℕ. All quantifiers over edges
exclude the diagonal. The auxiliary finite result allows at most two colours.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Cardinal

abbrev OmegaOne := (ℵ₁ : Cardinal.{0}).ord.ToType
abbrev OmegaTwo := (Order.succ (ℵ₁ : Cardinal.{0})).ord.ToType

@[simp] theorem size_one : #OmegaOne = ℵ₁ := by
  exact mk_ord_toType _

@[simp] theorem size_two : #OmegaTwo = Order.succ ℵ₁ := by
  exact mk_ord_toType _

/-- Both entries may coincide. -/
def UsesTwo {V K : Type*} (c : PairColoring V K) (s : Set V) (a b : K) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c.color x y = a ∨ c.color x y = b

universe u v

def TwoBound (V : Type u) (K : Type v) (μ : Cardinal.{u}) : Prop :=
  ∀ c : PairColoring V K, ∃ s : Set V, #s = μ ∧ ∃ a b, UsesTwo c s a b

/-- The finite-colour assertion in Theorem 1.1. -/
def FiniteBound (V : Type) : Prop :=
  ∀ d : ℕ, 0 < d → TwoBound V (Fin d) ℵ₁

/-- The implication asked about in Question 10.1. -/
def Question : Prop :=
  𝔠 ≠ (ℵ₁ : Cardinal.{0}) → ¬ BracketArrow.{0} (Order.succ ℵ₁) ℵ₁ ℵ₀

theorem question_iff :
    Question ↔ (𝔠 ≠ (ℵ₁ : Cardinal.{0}) → ∃ c : PairColoring OmegaTwo ℕ,
      ∀ s : Set OmegaTwo, #s = ℵ₁ → ∀ k, ∃ x ∈ s, ∃ y ∈ s, x < y ∧ c.color x y = k) := by
  rw [Question, bracketArrow_iff size_two mk_nat, not_pairBracket_iff]
  simp only [AllColors, ← PairColoring.mem_colorsOn_iff_lt]
  rfl

theorem under_ch (h : 𝔠 = (ℵ₁ : Cardinal.{0})) : BracketArrow.{0} (Order.succ ℵ₁) ℵ₁ ℵ₀ :=
  (bracketArrow_iff size_two mk_nat).mpr (pairBracket_of_ch h size_two.ge)

private theorem third (a b : Fin 3) : ∃ r : Fin 3, r ≠ a ∧ r ≠ b := by
  by_cases h : (0 : Fin 3) = a ∨ (0 : Fin 3) = b
  · by_cases k : (1 : Fin 3) = a ∨ (1 : Fin 3) = b
    · exact ⟨2, by omega, by omega⟩
    exact ⟨1, not_or.mp k⟩
  exact ⟨0, not_or.mp h⟩

/-- Modulo three omits a whole infinite arithmetic progression on *one* set. -/
theorem omit_residue {V : Type} (h : TwoBound V (Fin 3) ℵ₁)
    (c : PairColoring V ℕ) :
    ∃ s : Set V, #s = ℵ₁ ∧ ∃ r : Fin 3, ∀ n : ℕ, c.Omits s (3 * n + r.val) := by
  let f : ℕ → Fin 3 := fun k => ⟨k % 3, Nat.mod_lt k (by decide)⟩
  obtain ⟨s,hs,a,b,hc⟩ := h (c.recolor f)
  obtain ⟨r,ha,hb⟩ := third a b
  refine ⟨s,hs,r,fun n => PairColoring.omits_iff.mpr ?_⟩
  intro x hx y hy ne he
  have hh : f (c.color x y) = a ∨ f (c.color x y) = b := hc x hx y hy ne
  have hr : f (c.color x y) = r := by
    apply Fin.ext
    change c.color x y % 3 = _
    omega
  rw [hr] at hh
  exact hh.elim ha hb

theorem pairBracket_of_three {V : Type} (h : TwoBound V (Fin 3) ℵ₁) :
    PairBracket V ℕ ℵ₁ := by
  intro c
  obtain ⟨s,hs,r,hr⟩ := omit_residue h c
  exact ⟨s,hs,_,hr 0⟩

theorem bracket_of_finite {V : Type} (size : #V = Order.succ ℵ₁) (h : FiniteBound V) :
    BracketArrow.{0} (Order.succ ℵ₁) ℵ₁ ℵ₀ :=
  (bracketArrow_iff size mk_nat).mpr (pairBracket_of_three (h 3 (by decide)))

theorem refute_of_finite {V : Type} (size : #V = Order.succ ℵ₁)
    (hc : 𝔠 = Order.succ (ℵ₁ : Cardinal.{0})) (h : FiniteBound V) : ¬ Question :=
  fun q => q (hc.symm ▸ (Order.lt_succ (ℵ₁ : Cardinal.{0})).ne') (bracket_of_finite size h)

/-- A monochromatic conclusion fails at the same continuum, already for two colours. -/
theorem sharp (hc : 𝔠 = Order.succ (ℵ₁ : Cardinal.{0})) : ¬ PairPartition OmegaTwo Bool ℵ₁ := by
  have hs : #OmegaTwo ≤ #(ℕ → Bool) := by
    simp only [size_two, mk_arrow, mk_bool, mk_nat, lift_id, two_power_aleph0, hc, le_refl]
  obtain ⟨e⟩ := hs
  simpa only [mk_nat,succ_aleph0] using Sierpinski.bad_coloring mk_nat.ge e

end InfinitaryCombinatorics.Formalizations.CHBracket
