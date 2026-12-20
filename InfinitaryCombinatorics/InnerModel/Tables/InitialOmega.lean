import InfinitaryCombinatorics.InnerModel.Tables.CardinalInterval

/-! # The first ω elements of an infinite set of ordinals -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w B c : M.Domain}

theoremₛ firstOmega (hw : M.IsOmega w) (ord : M.IsOrdinal c)
    (sub : M.MemberSubset B c) (infinite : ¬ Finite_d I w B) :
    ∃ g, M.IsSetFunctionFromTo I g w B ∧ Products.Sorted I g := by
  obtain_dep ⟨R, a, rel, wo, typ⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I ord sub
  have oa := typ.isOrdinal Z I wo
  obtain_dep ⟨h, iso, ran⟩ := typ
  have fn : M.IsSetFunctionFromTo I h B a := by
    refine ⟨iso.1, iso.2.1, ?_⟩
    intro x xb
    obtain_dep ⟨y, xy⟩ := (iso.2.1 x).mp xb
    exact ⟨y, (ran y).mpr ⟨x, xy⟩, xy⟩
  have bij : M.IsSetBijectionFromTo I h B a := by
    refine ⟨⟨fn, iso.isSetInjective Z I wo⟩, ?_⟩
    intro y ya
    obtain_dep ⟨x, xy⟩ := (ran y).mp ya
    exact ⟨x, fn.input_mem_of_pairMember xy, xy⟩
  have wa : M.MemberSubset w a := by
    rcases KP.ordinal_trichotomy_l K (hw.isOrdinal K) oa with eq | lt | aw
    · exact eq ▸ fun _ m => m
    · exact oa.transitive w lt
    exact (infinite ⟨a, aw, h, bij.1⟩).elim
  obtain_dep ⟨f, inv, back⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  obtainₛ g, res := ⟪f ↾ w⟫ using I via Z
  refine ⟨g, res.isSetFunctionFromTo inv.1.1 wa, ?_⟩
  intro i j r s ij ir js
  have ri := (back i r).mp ((res.2 i r).mp ir).2
  have sj := (back j s).mp ((res.2 j s).mp js).2
  exact ((rel r s).mp ((iso.relation_iff_mem Z I wo ri sj).mpr ij)).2.2

end InfinitaryCombinatorics.DoddJensen.Tables
