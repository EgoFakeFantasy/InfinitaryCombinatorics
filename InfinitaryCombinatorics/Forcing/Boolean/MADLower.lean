import InfinitaryCombinatorics.Forcing.Boolean.LocalEnumeration
import InfinitaryCombinatorics.Forcing.Boolean.AlmostDisjoint

/-! Extend a locally almost disjoint enumeration to a global one, then
apply the existing escape theorem. The last step distributes over the
possible indices of a mixed element of the internal family. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate ValidAD_d / validAD_m (w D A f) in M using I :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(f,D,A) ∧ almostDisjoint_sat_l(w,A)⟫

namespace Point
variable {J : Type} {κ : Cardinal} (U : Point B)

theorem not_ad_size (h : MADValue B κ) (g : J → Name B)
    (inj : ∀ V : Point B, Function.Injective (fun j => V.proj (g j))) (small : #J < κ)
    (d : J → ℕ → B) (hd : ADNames d) :
    NotADSize_d U.pairs (U.proj naturals) (U.proj (family g)) := by
  intro a bij maxA
  obtain ⟨A,rfl⟩ := U.onto a
  have zf := ZFC.models_zf_l U.models_zfc
  obtain ⟨_,inv⟩ := Structure.Equinumerous.symm zf U.pairs bij
  obtain ⟨_,inc⟩ := maxA.1
  have inf := U.infinite_index g (ZF.exists_compositionInjection zf U.pairs inc inv.1)
  obtain ⟨F,b⟩ := bij
  obtain ⟨f,rfl⟩ := U.onto F
  let p := value (((args A f).push (family g)).push naturals)
    (validAD_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
  have read : Reads p (fun V => ValidAD_d V.pairs (V.proj naturals)
      (V.proj (family g)) (V.proj A) (V.proj f)) := by
    intro V
    unfold p
    rw [← V.truth,validAD_sat_l V.pairs V.extensional]
    rfl
  have hp := (read U).mpr ⟨b,maxA.2.1⟩
  obtain ⟨t,onP,offP⟩ := local_enum g (fun j => real (d j)) A f p
    (fun V hv => ((read V).mp hv).1)
  have valid (V : Point B) : ∃ Y, AlmostDisjoint_d V.model (V.proj naturals) Y ∧
      (∀ j, V.model.mem (V.proj (t j)) Y) ∧ Function.Injective (fun j => V.proj (t j)) := by
    by_cases hv : V.holds p
    · obtain ⟨fn,ad⟩ := (read V).mp hv
      exact ⟨V.proj A,ad,fun j => fn.1.1.output_mem_of_pairMember (onP V hv j),
        fun i j e => inj V (fn.1.2 _ _ _ (onP V hv i)
          (by rw [show V.proj (t i) = V.proj (t j) from e]; exact onP V hv j))⟩
    · refine ⟨_,V.ad_family hd,fun j => ?_,fun i j e => V.ad_injective hd ?_⟩
      · rw [offP V hv j]
        exact V.in_family (fun j => real (d j)) j
      · exact ((offP V hv i).symm.trans e).trans (offP V hv j)
  have globalAD : ADNames (fun j => bits (t j)) := by
    constructor
    · intro j
      apply infiniteValue_iff.mp
      refine top_unique (le_of_points fun V _ => ?_)
      obtain ⟨_,ad,mem,_⟩ := valid V
      exact (large_reads _ V).mpr (ad.1 _ (mem j)).2
    · intro i j ne
      refine bot_unique (le_of_points fun V hit => ?_)
      obtain ⟨_,ad,mem,sep⟩ := valid V
      exact (ne (sep (ad.2 _ (mem i) _ (mem j) ((overlap_reads _ _ V).mp hit)))).elim
  obtain ⟨x,hx,esc⟩ := h.2 J inf small _ globalAD
  have large := (large_reads (real x) U).mp (by
    rw [bits_real,infiniteValue_iff.mpr hx]
    exact U.top)
  obtain ⟨a,ha,hit⟩ := maxA.2.2 _ (U.real_subset x) large
  obtain ⟨y,rfl⟩ := U.onto a
  have image := (Reads.someOf g (p := fun z => entry z y f)
    (R := fun V z => V.model.PairMember V.pairs z (V.proj y) (V.proj f))
    (fun z => entry_reads z y f) U).mpr (b.2 _ ha)
  apply U.bot
  apply U.mono ((U.inf _ _).mpr ⟨(U.inf _ _).mpr ⟨hp,(overlap_reads _ _ U).mpr hit⟩,image⟩)
  rw [inf_iSup_eq]
  refine iSup_le fun j => le_of_points fun V hv => ?_
  rw [V.inf,V.inf] at hv
  have e := ((read V).mp hv.1.1).1.1.1.1.2 _ _ _
    ((entry_reads _ _ _ V).mp hv.2) (onP V hv.1.1 j)
  have hy := (overlap_reads _ _ V).mp hv.1.2
  change Overlap_d V.model (V.proj naturals) (V.proj (real x)) (V.proj y) at hy
  rw [e] at hy
  have pos := (overlap_reads _ _ V).mpr hy
  rwa [overlap,bits_real,esc j] at pos

end Point
end InfinitaryCombinatorics.Forcing.Boolean
