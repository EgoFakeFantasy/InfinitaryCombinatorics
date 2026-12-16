import InfinitaryCombinatorics.PCF.GapRectangle

/-!
# Actual one-dimensional tests on a single first-gap ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}
  {M N : Set ℕ} {d m : ℕ} {W : Ideal (Point δ × ℕ)}

theorem FirstGapLadder.slot_screen (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (n : ℕ) :
    (∃ b, ∀ x ≥ b, (e x,aboveSlot a n (e x)) ∈ G (c n)) ∧
    ∀ ν < c n, ∃ b, ∀ x ≥ b, (e x,aboveSlot a n (e x)) ∉ G ν := by
  let r (j : Point δ) := (j,aboveSlot a n j)
  have hz : ((Ideal.finiteSet ℕ).pushforward e).IsProper :=
    Ideal.finiteSet_isProper.pushforward _
  have hh := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size)
    (fun j => (h.size j.1).trans (base_lt_horizontalRow k _ _)) hz r).mp (p.actual n)
  exact ⟨ladder_test_tail hh.1,fun ν hν => ladder_test_tail (hh.2 ν hν)⟩

/-- A fixed station floor, obtained before the ladder is extracted,
is used for the upper screen. Neither iterated limit would suffice. -/
theorem FirstGapLadder.upper_screen (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hs : TracePlateau k μ G S d) (M N : Set ℕ) :
    (gapRectangle e a M N).Eventually (G (c 0)) := by
  obtain ⟨b,hb⟩ := (p.slot_screen h 0).1
  refine gapRectangle.eventual ⟨max b d,fun x _ hx y _ hy => ?_⟩
  exact h.system.transitive _ (e x,0) (hb x (le_of_max_le_left hx))
    (hs.tail _ (p.sites x).1 _ ((le_of_max_le_right hy).trans (Nat.le_add_left _ _)))

end InfinitaryCombinatorics.PCF
