import InfinitaryCombinatorics.Forcing.MillerSuccessor
import InfinitaryCombinatorics.Forcing.MathiasSuccessor
import InfinitaryCombinatorics.Forcing.LongExact

/-! Applications to long limits. The remaining hypotheses concern
the tower itself. Factoring through the indicated successor supplies
the new reals over every earlier name. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal

namespace LongLimit
variable {B I : Type} [CompleteBooleanAlgebra B] [LinearOrder I]
  {P : I → Type} [∀ i, Preorder (P i)]
  {e : ∀ i, CompleteLatticeHom (Completion (P i)) B}
  (h : LongLimit e) (reg : Order.cof I = #I) (proper : ∀ i, ProperOnClub (P i))
  (size : ∀ i, #(P i) ≤ 𝔠) (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
  (regular : (#I).IsRegular)

include h reg proper size ch regular

open RelativeMiller in
theorem miller_steps
    (j : ∀ i, CompleteLatticeHom (Completion (Stage (P i))) B)
    (factor : ∀ i, e i = (j i).comp projection.embed) :
    DominatingValue PartitionName PartitionName (leStar (B := B)) #I ∧
    LongContinuumValue B #I := by
  refine h.unbounded_steps reg proper size ch regular fun i =>
    ⟨_,partition.liftName (j i),fun w hw => ?_⟩
  rw [factor]
  exact (lift_leStar (j i) digit (liftName projection.embed w)).trans
    ((congrArg (j i) (unbounded hw)).trans (map_bot _))

open RelativeMathias in
theorem mathias_steps
    (j : ∀ i, CompleteLatticeHom (Completion (Stage (P i))) B)
    (factor : ∀ i, e i = (j i).comp projection.embed) :
    DominatingValue InfiniteName (fun _ => True) (splits (B := B)) #I ∧
    BoundingValue PartitionName PartitionName (leStar (B := B)) #I ∧
    DominatingValue PartitionName PartitionName (leStar (B := B)) #I ∧
    LongContinuumValue B #I := by
  constructor
  · refine h.unsplit_steps reg proper size ch fun i => ⟨j i ∘ generic,?_,fun w => ?_⟩
    · intro k
      simpa only [map_iSup,map_top,Function.comp_apply] using
        congrArg (j i) (RelativeMathias.infinite k)
    rw [factor]
    have z := congrArg (j i) (unsplit w)
    simpa only [splits,infiniteValue,map_iInf,map_iSup,map_inf,map_compl',map_bot,
      Function.comp_apply,CompleteLatticeHom.comp_apply] using z
  refine h.dominating_steps reg proper size ch regular fun i => ?_
  obtain ⟨v,hv,dom⟩ := RelativeMathias.dominates (P := P i)
  refine ⟨_,hv.liftName (j i),fun w hw => ?_⟩
  rw [factor]
  exact (lift_leStar (j i) (liftName projection.embed w) v).trans
    ((congrArg (j i) (dom w hw)).trans (map_top _))

end LongLimit
end InfinitaryCombinatorics.Forcing
