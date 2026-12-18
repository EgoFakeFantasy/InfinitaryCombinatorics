import ContinuumCover

/-! Finite liminf, the exact obstruction at m+1 and the zero case. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WidthCoding
open YesMetaZFC.SetTheory.Combinatorics
variable {w h k A J E L i j f g s B X Y v R P N m t F H c a b D : M.Domain}

variable {n : M.Domain}

/-- The first m+1 codes cannot be localized by one slalom.
An injection of n into the original family suffices. -/
theoremₛ escaping_codes (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (fh : M.IsSetFunctionFromTo pairs h w w) (lim : Liminf_d M w h m)
    (sn : M.SuccessorOf n m) (hn : M.mem n w) :
    ∃ D, M.CardinalLessOrEqual pairs D n ∧
      (∀ f, M.mem f D → M.IsSetFunctionFromTo pairs f w w) ∧
      ∀ s, Bounded pairs w h s → ∃ f, M.mem f D ∧ ¬ Captures M w f s := by
  obtain_dep ⟨F,ed,j,hj⟩ := difference_family Z hw power
  have ord := hw.isOrdinal kp
  have np : M.MemberSubset n P := fun x hx =>
    (power x).mpr (ord.transitive.memberSubset (ord.transitive n hn x hx))
  obtain_dep ⟨e,he⟩ := ZF.exists_inclusionInjection zf pairs np
  obtain_dep ⟨D,_,fam,eq⟩ := take_ed_family Z ed (ZF.exists_compositionInjection zf pairs he hj)
  obtain_dep ⟨u,hu⟩ := eq.symm zf pairs
  refine ⟨D,⟨u,hu.1⟩,fam.1,fun s slots => ?_⟩
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨f,hf⟩ := narrow_captured Z hw lim.1 (narrow Z hw fh lim) slots fam
    (fun g hg => Classical.byContradiction fun miss => no ⟨g,hg,miss⟩)
  obtain_dep ⟨l,hl⟩ := eq
  exact ZF.finite_ordinal_not_le_l pairs zf hw n hn m sn.predecessor_mem
    (ZF.exists_compositionInjection zf pairs hl.1 hf)

theoremₛ below_successor (hw : M.IsOmega w) (hm : M.mem m w) (sn : M.SuccessorOf n m)
    (lt : M.mem a n) (size : M.CardinalLessOrEqual pairs A a) :
    M.CardinalLessOrEqual pairs A m := by
  rcases (sn a).mp lt with am | eq
  · obtain_dep ⟨i,hi⟩ := ZF.exists_inclusionInjection zf pairs
      (((hw.isOrdinal kp).mem hm).transitive.memberSubset am)
    obtain_dep ⟨e,he⟩ := size
    exact ZF.exists_compositionInjection zf pairs he hi
  exact (Z.1.eq_of_same_members a m eq) ▸ size

/-- If slots are empty cofinally often even one real cannot be
localized. The argument does not require the slalom to fill its slots. -/
theoremₛ no_capture (hw : M.IsOmega w) (fh : M.IsSetFunctionFromTo pairs h w w)
    (lim : Liminf_d M w h m) (empty : ∀ j, ¬ M.mem j m)
    (sl : Bounded pairs w h s) (ff : M.IsSetFunctionFromTo pairs f w w) :
    ¬ Captures M w f s := by
  rintro ⟨t,ht,all⟩
  obtain_dep ⟨i,hi,ti,small⟩ := narrow Z hw fh lim t ht
  obtain_dep ⟨x,hx,ix⟩ := ff.2.2 i hi
  obtain_dep ⟨d,_,id,B,⟨e,inj⟩,sub⟩ := sl i hi
  have late : ¬ M.mem i t := fun it =>
    KP.mem_irrefl_d kp i (((hw.isOrdinal kp).mem hi).transitive t ti i it)
  obtain_dep ⟨j,hj,_⟩ := inj.1.2.2 x (sub x hx (all i hi late x hx ix))
  exact empty j (small d id j hj)

end WidthCoding

end InfinitaryCombinatorics.CountableSupport
