import Formalizations.CHBracket.RealBits

/-!
# A finite prefix isolates each point of a monotone set from its tail

If a later point shares this prefix, comparison with the immediate
successor of the original point reverses direction at exactly the
same bit. Only the constancy of the direction on triples is used.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Sierpinski
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

variable {w c P H f x y t i : M.Domain} (zf : M.Models ZF)
include zf

theorem direction (hw : M.IsOmega w) (hi : M.mem i w) (pre : Same_d I f x y i)
    (diff : ¬ (Bit_d I f x i ↔ Bit_d I f y i)) :
    Up_d I w f x y ↔ Bit_d I f y i := by
  constructor
  · rintro ⟨j,hj,prev,left,right⟩
    rcases (hw.isOrdinal (ZF.modelsKP zf)).compare_eq_l zf.1 hi hj with rfl|a|a
    · exact right
    · exact (diff (prev _ a)).elim
    exact (left ((pre _ a).mpr right)).elim
  exact fun h => ⟨i,hi,pre,fun l => diff (iff_of_true l h),h⟩

theorem opposite (hw : M.IsOmega w) (hi : M.mem i w) (pre : Same_d I f x y i)
    (diff : ¬ (Bit_d I f x i ↔ Bit_d I f y i))
    (prev : Same_d I f x t i) (same : Bit_d I f x i ↔ Bit_d I f t i) :
    ¬ (Up_d I w f x y ↔ Up_d I w f y t) := by
  have q : Same_d I f y t i := fun j hj => (pre j hj).symm.trans (prev j hj)
  have d : ¬ (Bit_d I f y i ↔ Bit_d I f t i) := fun e => diff (same.trans e.symm)
  rw [direction I zf hw hi pre diff,direction I zf hw hi q d]
  exact d

theorem tail_cut (hw : M.IsOmega w) (hc : M.IsOrdinal c) (power : M.IsPowerSetOf P w)
    (hf : M.IsSetInjectionFromTo I f c P) (hs : M.MemberSubset H c)
    (mono : ∀ a, M.mem a H → ∀ b, M.mem b H → ∀ d, M.mem d H →
      M.mem a b → M.mem b d → (Up_d I w f a b ↔ Up_d I w f b d))
    (hx : M.mem x H) : ∃ n, M.mem n w ∧ Cut_d I H f n x := by
  obtainₛ D, hD := ⟪y ∈ H | x ∈ y⟫ using I
  by_cases existsLater : ∃ y, M.mem y D
  · obtain ⟨y,hy,first⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf) existsLater
    obtain ⟨yh,xy⟩ := (hD _).mp hy
    have ne : x ≠ y := fun e => KP.mem_irrefl_d (ZF.modelsKP zf) _ (e ▸ xy)
    obtain ⟨i,hi,pre,diff⟩ := gap I zf hw power hf (hs _ hx) (hs _ yh) ne
    obtain ⟨n,hn,nw⟩ := hw.1.2 _ hi
    refine ⟨n,nw,fun t ht xt same => ?_⟩
    have agree := same _ hn.predecessor_mem
    rcases hc.compare_eq_l zf.1 (hs _ yh) (hs _ ht) with rfl|yt|ty
    · exact diff agree
    · exact opposite I zf hw hi pre diff (fun j hj => same j ((hn j).mpr (.inl hj)))
        agree (mono _ hx _ yh _ ht xy yt)
    exact first t ((hD t).mpr ⟨ht,xt⟩) ty
  obtain ⟨n,_,hn⟩ := hw.1.1
  exact ⟨n,hn,fun y hy xy => (existsLater ⟨y,(hD y).mpr ⟨hy,xy⟩⟩).elim⟩

end Sierpinski

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
