import Formalizations.CHBracket.RamseyEmbedding
import Formalizations.CHBracket.Small

/-!
# Families of hereditary size at most κ

A cardinal bound in the next universe both witnesses smallness and
allows unions indexed by sets of well-founded sets.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

namespace Reflection
variable {κ : Cardinal.{0}} {T S : Type 1} {s t : Set T}

abbrev Fits (κ : Cardinal.{0}) (X : Type 1) := #X ≤ lift.{1} κ

theorem Fits.small (h : Fits κ T) : Small.{0} T := by
  have a : #(ULift.{1} (Stage κ)) = lift.{1} κ := by rw [mk_uLift,Stage,mk_ord_toType]
  obtain ⟨e⟩ := h.trans_eq a.symm
  exact small_of_injective e.injective

theorem Fits.sub (h : Fits κ t) (l : s ⊆ t) : Fits κ s := (mk_le_mk_of_subset l).trans h

theorem Fits.range (h : Fits κ T) (f : T → S) : Fits κ (Set.range f) :=
  mk_range_le.trans h

theorem Fits.lift_range {Y : Type} (h : #Y ≤ κ) (f : Y → T) : Fits κ (Set.range f) := by
  simpa only [lift_id',lift_id] using (mk_range_le_lift (f := f)).trans (lift_le.mpr h)

variable (l : ℵ₀ ≤ κ)

theorem Fits.large (l : ℵ₀ ≤ κ) : ℵ₀ ≤ lift.{1} κ := aleph0_le_lift.mpr l

include l
theorem Fits.single (x : T) : Fits κ ({x} : Set T) :=
  (mk_singleton _).trans_le (one_le_aleph0.trans (large l))

theorem Fits.plus (a : Fits κ s) (b : Fits κ t) : Fits κ ↥(s ∪ t) :=
  (mk_union_le s t).trans ((add_le_add a b).trans_eq (add_eq_self (large l)))

theorem Fits.bunch (a : Fits κ T) (f : T → Set S) (b : ∀ x, Fits κ (f x)) :
    Fits κ (⋃ x, f x) := by
  exact (mk_iUnion_le f).trans ((mul_le_mul' a (ciSup_le' b)).trans_eq (mul_eq_self (large l)))

theorem Fits.lift_bunch {Y : Type} (a : #Y ≤ κ) (f : Y → Set S) (b : ∀ x, Fits κ (f x)) :
    Fits κ (⋃ x, f x) := by
  have u := mk_iUnion_le_lift f
  simp only [lift_id'] at u
  exact u.trans ((mul_le_mul' (lift_le.mpr a) (ciSup_le' b)).trans_eq (mul_eq_self (large l)))

theorem Fits.cross (a : Fits κ T) (b : Fits κ S) : Fits κ (T × S) := by
  unfold Fits
  rw [mk_prod]
  simp only [lift_id]
  exact (mul_le_mul' a b).trans_eq (mul_eq_self (large l))

omit l

theorem Fits.maps {Y : Type} (a : Fits κ T) (M : MeasureAt κ) (b : #Y < κ) :
    Fits κ (Y → T) := by
  have u := M.hull.function_size b (mk_ord_toType κ).le
  rw [mk_arrow,mk_ord_toType] at u
  simp only [lift_id] at u
  unfold Fits
  rw [mk_arrow,lift_id']
  exact (power_le_power_right a).trans (by rw [← lift_power]; exact lift_le.mpr u)

end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
