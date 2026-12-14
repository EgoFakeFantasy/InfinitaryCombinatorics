import InfinitaryCombinatorics.Forcing.EDSplit
import InfinitaryCombinatorics.Forcing.EDUnbounded
import InfinitaryCombinatorics.Forcing.EDSeparation

/-! Simultaneous ED values without hypotheses on the initial
bounding or splitting numbers. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

theorem ed_coordinate_values {κ : Cardinal.{0}} (reg : κ.IsRegular)
    (unc : ℵ₀ < κ) (pow : κ ^ ℵ₀ = κ) :
    ∃ C : Presentation κ.ord.ToType (· ≠ ·), C.ContinuumValue ∧
      BoundingValue PartitionName PartitionName (leStar (B := C.Algebra)) ℵ₁ ∧
      DominatingValue InfiniteName (fun _ => True) (splits (B := C.Algebra)) ℵ₁ ∧
      DominatingValue (fun x : ℕ → ℕ → C.Algebra => ∀ j, InfiniteName (x j))
        (fun _ => True) (fun x s => ⨅ j, splits (x j) s) ℵ₁ ∧
      SharedValues C.Algebra κ ∧ TailPair C.Algebra different κ κ ∧
      ∀ h : ℕ → ℕ, {n | 0 < h n}.Infinite → TailPair C.Algebra (avoided h) κ κ := by
  obtain ⟨C,c,shared,ed,anti⟩ := ed_values reg unc pow
  obtain ⟨f⟩ := (show #(ℵ₁ : Cardinal.{0}).ord.ToType ≤ #κ.ord.ToType from by
    rw [mk_ord_toType,mk_ord_toType]
    exact aleph_one_le_iff.mpr unc)
  have sz : #(range f) = ℵ₁ := by
    simpa only [lift_id,mk_ord_toType] using mk_range_eq_of_injective f.injective
  obtain ⟨s,t⟩ := C.coordinate_s sz
  exact ⟨C,c,C.coordinate_b sz,s,t,shared,ed,anti⟩

end InfinitaryCombinatorics.Forcing.StemIteration
