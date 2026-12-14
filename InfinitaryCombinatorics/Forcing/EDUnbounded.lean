import InfinitaryCombinatorics.Forcing.EDDiagonal

/-! Every ℵ₁-sized set of ED coordinates is strongly unbounded.
No family in the ground model is needed. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

namespace Presentation
variable {I : Type} [LinearOrder I] (C : Presentation I (· ≠ ·))

theorem unbounded_coordinates {S : Set I} (size : #S = ℵ₁)
    {v : ℕ → ℕ → C.Algebra} (hv : PartitionName v) :
    ∃ i ∈ S, leStar (C.real i) v = ⊥ := by
  classical
  by_contra! bad
  refine C.diagonal size v hv.1 (fun i hi => ?_)
  have pos := bad i hi
  unfold leStar at pos
  obtain ⟨l,h⟩ := positive_join pos
  obtain ⟨_,⟨p,rfl⟩,le⟩ := cone_dense.2 _ h
  obtain ⟨q,qp,lq⟩ := C.extend EventuallyDifferent.large i p l
  let k := C.len i q
  have test : cone q ≤ relationValue (· ≤ ·) (C.real i k) (v k) :=
    (cone_mono qp).trans (le.trans ((iInf_le _ k).trans (iInf_le _ lq)))
  obtain ⟨r,m,append⟩ := C.append_fixed EventuallyDifferent.large i q
  refine ⟨r,k,fun n => ?_⟩
  obtain ⟨s,sq,_,hit,same⟩ := append (max m n + 1)
    (Nat.lt_succ_of_le (le_max_left _ _))
  refine ⟨s,same,fun t tn => ?_⟩
  by_contra nz
  have big : max m n + 1 ≤ t := relationValue.decide nz (inf_le_left.trans hit)
    inf_le_right (inf_le_left.trans ((cone_mono sq).trans test))
  exact tn.not_ge ((le_max_right m n).trans ((Nat.le_succ _).trans big))

theorem coordinate_b {S : Set I} (size : #S = ℵ₁) :
    BoundingValue PartitionName PartitionName (leStar (B := C.Algebra)) ℵ₁ := by
  refine ⟨⟨C.real '' S,mk_image_le.trans_eq size,?_,?_⟩,fun _ small => small_bounded small⟩
  · rintro _ ⟨i,_,rfl⟩
    exact C.partition EventuallyDifferent.large i
  intro v hv
  obtain ⟨i,hi,miss⟩ := C.unbounded_coordinates size hv
  exact bot_unique ((iInf_le_of_le (C.real i) (iInf_le _ (mem_image_of_mem _ hi))).trans_eq miss)

end Presentation

end InfinitaryCombinatorics.Forcing.StemIteration
