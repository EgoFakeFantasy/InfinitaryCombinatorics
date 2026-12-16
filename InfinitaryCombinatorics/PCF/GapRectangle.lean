import InfinitaryCombinatorics.PCF.CrossThin

/-!
# A single stripe ideal on the original positive entries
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

/-- The two axes are subsets of the *original* station and height
indices. Small means confined, on this mesh, to the union of one
bounded station stripe and one bounded height stripe. -/
def gapRectangle (e : ℕ → Point δ) (a : ℕ) (M N : Set ℕ) : Ideal (Point δ × ℕ) where
  Small P := ∃ b : ℕ, ∀ x ∈ M, b ≤ x → ∀ y ∈ N, b ≤ y → ¬ P (e x,a+y+1)
  empty_small := ⟨0,fun _ _ _ _ _ _ h => h⟩
  subset_small := by
    rintro _ _ ⟨b,h⟩ h'
    exact ⟨b,fun _ hx hl _ hy hr he => h _ hx hl _ hy hr (h' _ he)⟩
  union_small := by
    rintro _ _ ⟨b,h⟩ ⟨d,h'⟩
    exact ⟨max b d,fun _ hx hl _ hy hr he => he.elim
      (h _ hx (le_of_max_le_left hl) _ hy (le_of_max_le_left hr))
      (h' _ hx (le_of_max_le_right hl) _ hy (le_of_max_le_right hr))⟩

theorem gapRectangle.proper (e : ℕ → Point δ) (a : ℕ)
    (hM : ThickAxis M) (hN : ThickAxis N) :
    (gapRectangle e a M N).IsProper := by
  rintro ⟨b,h⟩
  obtain ⟨x,hx,hm⟩ := hM b
  obtain ⟨y,hy,hn⟩ := hN b
  exact h _ (hm 0 (Nat.zero_le _)) hx _ (hn 0 (Nat.zero_le _)) hy trivial

theorem gapRectangle.eventual {P : Point δ × ℕ → Prop}
    (h : ∃ b : ℕ, ∀ x ∈ M, b ≤ x → ∀ y ∈ N, b ≤ y → P (e x,a+y+1)) :
    (gapRectangle e a M N).Eventually P := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun _ hx hl _ hy hr hh => hh (hb _ hx hl _ hy hr)⟩

/-- Convert an actual Fréchet test, not a statement about an unspecified
ultrafilter, into an explicit tail estimate. -/
theorem ladder_test_tail {P : Point δ → Prop}
    (h : ((Ideal.finiteSet ℕ).pushforward e).Eventually P) :
    ∃ b, ∀ x ≥ b, P (e x) := by
  have hf : Set.Finite {x | ¬ P (e x)} := h
  obtain ⟨b,hb⟩ := hf.bddAbove
  exact ⟨b+1,fun x hx => Classical.byContradiction fun hx' =>
    (not_le_of_gt hx) (hb (show x ∈ {y | ¬ P (e y)} from hx'))⟩

end InfinitaryCombinatorics.PCF
