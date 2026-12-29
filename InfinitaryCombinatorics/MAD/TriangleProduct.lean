import InfinitaryCombinatorics.MAD.TriangleIdeal
import InfinitaryCombinatorics.Filters.Duality
import Mathlib.Order.SuccPred.ENat

/-!
# Fubini products extending the triangular ideal

The outer coordinate selects a column and the inner coordinate runs
through the rows. Free ultrafilters on the rows turn a uniform width
bound into the same bound on the number of positive columns.
-/

namespace InfinitaryCombinatorics.SetIdeal.Triangular
open Set

/-- Read the column first in the Fubini product. -/
def code (z : ℕ × ℕ) : ℕ := Nat.pair z.2 z.1

theorem product_small_iff (U V : SetIdeal ℕ) (s : Set ℕ) :
    ((U.product V).pushforward code).Small (· ∈ s) ↔
      U.Small (fun i => Positive V {k | Nat.pair k i ∈ s}) :=
  product_small U V (code ⁻¹' s)

/-- A pseudointersection of the tails visits each column only finitely often. -/
theorem finite_column {s : Set ℕ} (hs : (chainPIdeal A).Small (· ∈ s)) (i : ℕ) :
    {k | Nat.pair k i ∈ s}.Finite := by
  have inj : Function.Injective (fun k => Nat.pair k i) :=
    fun _ _ h => (Nat.pair_eq_pair.mp h).1
  have fin : (s \ A (i+1)).Finite := (chainPIdeal_small A s).mp hs (i+1)
  apply (fin.preimage inj.injOn).subset
  exact fun k hk => ⟨hk,by simp [A]⟩

variable {U V : SetIdeal ℕ}

/-- All finitely many selected positive columns occur together on
arbitrarily late rows, where they are inside the triangle. -/
theorem positive_columns_le (hv : Admissible V) (ul : V.IsUltrafilterDual)
    {s : Set ℕ} {r : ℕ} (bound : ∀ k, (s ∩ C k).encard ≤ r) :
    {i : ℕ | Positive V {k | Nat.pair k i ∈ s}}.encard ≤ r := by
  apply le_of_not_gt
  intro high
  rw [← ENat.natCast_add_one_le_iff,← Nat.cast_succ] at high
  obtain ⟨F,sub,card⟩ := exists_subset_encard_eq high
  have fin := finite_of_encard_eq_coe card
  have good : {k | ∀ i ∈ F, Nat.pair k i ∈ s} ∈ dual V :=
    (Filter.eventually_all_finite fin).mpr fun i hi =>
      (ul.small_or_compl_small (fun k => Nat.pair k i ∈ s)).resolve_left (sub hi)
  obtain ⟨b,hb⟩ := fin.bddAbove
  obtain ⟨k,hk,late⟩ := (hv.free _ good).exists_gt b
  have inc : Nat.pair k '' F ⊆ s ∩ C k := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨hk i hi,i,(hb hi).trans late.le,rfl⟩
  have inj : Function.Injective (Nat.pair k) := fun _ _ h => (Nat.pair_eq_pair.mp h).2
  have bad := (encard_le_encard inc).trans (bound k)
  rw [inj.encard_image,card,Nat.cast_le] at bad
  exact Nat.not_succ_le_self r bad

/-- The outer ideal need only contain the finite sets. -/
theorem le_product (hu : Admissible U) (hv : Admissible V) (ul : V.IsUltrafilterDual) :
    PcfProject.Ideal.Le W ((U.product V).pushforward code) := by
  unfold W
  refine MADTheory.generatedMod_le_iff.mpr ⟨?_,?_⟩
  · rintro p ⟨r,bound⟩
    apply (product_small_iff U V {i | p i}).mpr
    exact hu.finite_small (finite_of_encard_le_coe
      (positive_columns_le hv ul (s := {i | p i}) (r := r) bound))
  · intro s hs
    apply (product_small_iff U V s).mpr
    exact U.subset_small U.empty_small fun i hit => hit (hv.finite_small (finite_column hs i))

/-- Coding the product of two free ultrafilters gives a free ultrafilter
whose dual ideal contains W. -/
theorem product_extension (hu : Admissible U) (hv : Admissible V)
    (uu : U.IsUltrafilterDual) (uv : V.IsUltrafilterDual) :
    Admissible ((U.product V).pushforward code) ∧
      ((U.product V).pushforward code).IsUltrafilterDual ∧
      PcfProject.Ideal.Le W ((U.product V).pushforward code) := by
  have le := le_product hu hv uv
  have ultra := (product_ultra U uu uv).pushforward code
  exact ⟨⟨ultra.1,fun i => le _ (admissible_W.2 i)⟩,ultra,le⟩

end InfinitaryCombinatorics.SetIdeal.Triangular
