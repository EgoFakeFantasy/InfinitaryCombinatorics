import InfinitaryCombinatorics.MAD.FiniteToOneCofinality
import Mathlib.Data.Nat.Find

/-!
# The ultrapower bound for prescribed depth tests

A threshold function induces a finite-to-one map to the last available
depth. To use the larger bound given by the cofinality of a fixed
ultrapower, we count the distinct ultrafilter images of these maps.
-/

namespace InfinitaryCombinatorics.Invariants
open Cardinal Set Filter SetIdeal

/-- Zero is the fallback value before any requirement is available. -/
def lastDepthAt (h : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.findGreatest (fun j => h j ≤ k) k

theorem lastDepthAt_finiteToOne (h : ℕ → ℕ) : FiniteToOne (lastDepthAt h) := by
  intro S fin
  obtain ⟨m,cap⟩ := fin.bddAbove
  refine (finite_Iio (max (m+1) (h (m+1)))).subset fun k hk => ?_
  apply mem_Iio.mpr
  apply lt_of_not_ge
  intro ge
  have le : m+1 ≤ lastDepthAt h k := Nat.le_findGreatest (P := fun j => h j ≤ k)
    ((le_max_left _ _).trans ge) ((le_max_right _ _).trans ge)
  exact Nat.not_succ_le_self _ (le.trans (cap hk))

theorem lastDepthAt_ready (h : ℕ → ℕ) :
    ∀ᶠ k in atTop, h (lastDepthAt h k) ≤ k :=
  (eventually_ge_atTop (h 0)).mono fun k hk =>
    Nat.findGreatest_spec (P := fun j => h j ≤ k) (Nat.zero_le _) hk

/-- A prescribed-filter variant of gaps_of_lt_covDfin. Its side
condition counts the ultrafilter images, not the threshold functions. -/
theorem gaps_of_lt_cof_germ {ι : Type} (p : FreeUltra) (h : ι → ℕ → ℕ)
    (few : #(range fun i => Ultrafilter.map (lastDepthAt (h i)) p.val) < covDfin)
    (size : #ι < Order.cof (Germ (p.val : Filter ℕ) ℕ)) :
    ∃ f : ℕ → ℕ, ∀ i, {k | ∃ j, h i j ≤ k ∧ k < f j} ∈ p.val := by
  obtain ⟨f,diag⟩ := diagonal_finiteToOne_images p (fun i => lastDepthAt (h i))
    (fun i => lastDepthAt_finiteToOne (h i)) (fun _ => id) few size
  refine ⟨f,fun i => ?_⟩
  have lt : ∀ᶠ k in (p.val : Filter ℕ), k < f (lastDepthAt (h i) k) := diag i
  exact (lt.and ((lastDepthAt_ready (h i)).filter_mono p.property)).mono
    fun k good => ⟨lastDepthAt (h i) k,good.2,good.1⟩

end InfinitaryCombinatorics.Invariants
