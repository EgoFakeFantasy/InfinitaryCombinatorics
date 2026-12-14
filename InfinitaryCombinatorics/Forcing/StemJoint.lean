import InfinitaryCombinatorics.Forcing.StemModels
import InfinitaryCombinatorics.Forcing.StemSplitting

/-! Simultaneous values in the same final Boolean algebra. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

namespace Presentation
variable {I : Type} [LinearOrder I] {R : ℕ → ℕ → Prop} (C : Presentation I R)

variable [Nonempty I] [NoMaxOrder I]

theorem dominating (large : Stem.AllowsLarge R) (unc : ℵ₀ < Order.cof I)
    (reg : Order.cof I = #I) (pow : #I ^ ℵ₀ = #I) :
    DominatingValue PartitionName PartitionName (leStar (B := C.Algebra)) #I := by
  have cnt := name_count C.final_eq (unc.trans_eq reg).le pow
  refine ⟨⟨{v | PartitionName v},(mk_set_le _).trans cnt,fun _ h => h,fun v hv =>
    top_unique (le_iSup_of_le v (le_iSup_of_le hv (leStar_self hv).ge))⟩,?_⟩
  intro J small v hv
  obtain ⟨i,h⟩ := C.read_family unc (small.trans_eq reg.symm) v hv
  exact ⟨_,(C.partition large i).map (E := fun _ => ℕ) (fun _ => id),fun j =>
    C.escape large (hv j) (h j) (· ≤ ·) id fun b m =>
      ⟨max m b + 1,Nat.lt_succ_of_le (le_max_left _ _),
        not_le.mpr (Nat.lt_succ_of_le (le_max_right _ _))⟩⟩

end Presentation

def SharedValues (B : Type) [CompleteBooleanAlgebra B] (κ : Cardinal) :=
  DominatingValue PartitionName PartitionName (leStar (B := B)) κ ∧
  BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ ∧
  UltraValue B κ ∧ Independent.IndependenceValue B κ

variable {κ : Cardinal.{0}}

private theorem shared {R : ℕ → ℕ → Prop} (C : Presentation κ.ord.ToType R)
    (large : Stem.AllowsLarge R) (reg : κ.IsRegular) (unc : ℵ₀ < κ) (pow : κ ^ ℵ₀ = κ) :
    SharedValues C.Algebra κ := by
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
  have r := C.reaping large (unc.trans_eq cof.symm) (cof.trans size.symm) power
  have d := C.dominating large (unc.trans_eq cof.symm) (cof.trans size.symm) power
  have cnt := (C.subset_count big.le power).trans_eq size
  rw [size] at r d
  exact ⟨d,r,ultraValue_of_reaping r cnt,Independent.value_of_reaping r unc cnt⟩

theorem hechler_values (reg : κ.IsRegular) (unc : ℵ₀ < κ) (pow : κ ^ ℵ₀ = κ) :
    ∃ C : Presentation κ.ord.ToType (· ≤ ·), C.ContinuumValue ∧ SharedValues C.Algebra κ ∧
      BoundingValue PartitionName PartitionName (leStar (B := C.Algebra)) κ ∧
      MADValue C.Algebra κ := by
  obtain ⟨C,c,b,_⟩ := hechler reg unc pow
  have size : #κ.ord.ToType = κ := mk_ord_toType _
  have cnt := (C.subset_count (unc.trans_eq size.symm).le
    (by rw [size,pow])).trans_eq size
  exact ⟨C,c,shared C Hechler.large reg unc pow,b,mad_of_bounding b unc cnt⟩

theorem ed_values (reg : κ.IsRegular) (unc : ℵ₀ < κ) (pow : κ ^ ℵ₀ = κ) :
    ∃ C : Presentation κ.ord.ToType (· ≠ ·), C.ContinuumValue ∧ SharedValues C.Algebra κ ∧
      TailPair C.Algebra different κ κ ∧
      ∀ h : ℕ → ℕ, {n | 0 < h n}.Infinite → TailPair C.Algebra (avoided h) κ κ := by
  obtain ⟨C,c,v,h⟩ := ed reg unc pow
  exact ⟨C,c,shared C EventuallyDifferent.large reg unc pow,v,h⟩

end InfinitaryCombinatorics.Forcing.StemIteration
