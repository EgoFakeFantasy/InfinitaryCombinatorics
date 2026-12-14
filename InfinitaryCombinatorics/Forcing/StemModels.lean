import InfinitaryCombinatorics.Forcing.StemContinuum
import InfinitaryCombinatorics.Forcing.StemLimit

/-! Two concrete finite support calculations, indexed by the initial
ordinal of a regular uncountable cardinal closed under countable powers. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

variable {κ : Cardinal.{0}}

private theorem at_regular (reg : κ.IsRegular) (unc : ℵ₀ < κ)
    (pow : κ ^ ℵ₀ = κ) {R : ℕ → ℕ → Prop} (large : Stem.AllowsLarge R)
    (f : ℕ → ℕ) (free : ∀ b m, ∃ a > m, ¬ R (f a) b) :
    ∃ C : Presentation κ.ord.ToType R, C.ContinuumValue ∧
      TailPair C.Algebra (fun _ => R) κ κ := by
  let I := κ.ord.ToType
  have size : #I = κ := mk_ord_toType _
  have cof : Order.cof I = κ := (Ordinal.cof_toType _).trans reg.cof_ord
  have big := unc.trans_eq size.symm
  haveI : Infinite I := aleph0_le_mk_iff.mp big.le
  haveI : NoMaxOrder I := by
    refine ⟨fun i => ?_⟩
    by_contra! top
    have l : Order.cof I ≤ 1 := Order.cof_le_one_iff.mpr ⟨i,top⟩
    exact unc.not_ge (cof.ge.trans (l.trans one_le_aleph0))
  have power : #I ^ ℵ₀ = #I := by rw [size,pow]
  obtain ⟨C⟩ := construct R big.le power
  have pair := C.tail_pair large (unc.trans_eq cof.symm) (cof.trans size.symm) f free
  rw [size] at pair
  exact ⟨C,C.continuum large big power,pair⟩

theorem hechler (reg : κ.IsRegular) (unc : ℵ₀ < κ) (pow : κ ^ ℵ₀ = κ) :
    ∃ C : Presentation κ.ord.ToType (· ≤ ·), C.ContinuumValue ∧
      BoundingValue PartitionName PartitionName (leStar (B := C.Algebra)) κ ∧
      DominatingValue PartitionName PartitionName (leStar (B := C.Algebra)) κ :=
  at_regular reg unc pow Hechler.large id fun b m =>
    ⟨max b m + 1,Nat.lt_succ_of_le (le_max_right _ _),
      not_le.mpr (Nat.lt_succ_of_le (le_max_left _ _))⟩

theorem ed (reg : κ.IsRegular) (unc : ℵ₀ < κ) (pow : κ ^ ℵ₀ = κ) :
    ∃ C : Presentation κ.ord.ToType (· ≠ ·), C.ContinuumValue ∧
      TailPair C.Algebra different κ κ ∧
      ∀ h : ℕ → ℕ, {n | 0 < h n}.Infinite → TailPair C.Algebra (avoided h) κ κ := by
  obtain ⟨C,c,v⟩ := at_regular reg unc pow EventuallyDifferent.large (fun a => a.unpair.1)
    (fun b m => ⟨Nat.pair b (m+1),Nat.right_le_pair _ _,by simp⟩)
  exact ⟨C,c,v,fun _ pos => SlalomBlocks.transfer pos v⟩

end InfinitaryCombinatorics.Forcing.StemIteration
