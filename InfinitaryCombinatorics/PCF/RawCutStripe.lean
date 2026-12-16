import InfinitaryCombinatorics.PCF.CutRowFiniteTest

/-!
# One stripe of raw inputs avoids the entire unshifted cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
/-- On X all late original positive rows and the terminal row avoid
every local row test of i. Each retained pair stays inside the
generator of its own terminal coordinate. -/
structure RawCutStripe (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (i : Point δ) (X : Set (Point δ)) (d : ℕ) : Prop where
  accumulates : i ∈ StrictLimitPoints X
  terminal : ∀ l ∈ X, ∀ n, (l,0) ∉ G (horizontalRow k n i)
  positive : ∀ l ∈ X, ∀ m ≥ d, (l,m+1) ∈ G (horizontalRow k 0 l) ∧
    ∀ n, (l,m+1) ∉ G (horizontalRow k n i)

theorem RawCutStripe.pairs (p : RawCutStripe k G i X d) (h : CutRowData k μ G C)
    (hx : l ∈ X) (hv : m = 0 ∨ d < m) :
    (l,m) ∈ G (horizontalRow k 0 l) ∧ ∀ n, (l,m) ∉ G (horizontalRow k n i) := by
  cases m with
  | zero =>
    exact ⟨(h.system.generates _).fiber (rowArray_regular h.aleph)
      (rowArray_progressive h.aleph h.size) rfl,p.terminal _ hx⟩
  | succ m =>
    exact p.positive l hx m (Nat.le_of_lt_succ
      (hv.resolve_left (Nat.succ_ne_zero _)))

theorem RawCutStripe.disjoint (p : RawCutStripe k G i X d) (f : FrozenTrace k G C i D) :
    Disjoint X (cutSlice C i D) :=
  Set.disjoint_left.mpr fun l hx hl => p.terminal l hx 0 (f.read l hl 0)

end InfinitaryCombinatorics.PCF
