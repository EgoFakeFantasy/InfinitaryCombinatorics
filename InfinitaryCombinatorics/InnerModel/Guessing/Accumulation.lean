import InfinitaryCombinatorics.InnerModel.Guessing.Arithmetic
import SquarePullback
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison
import YesMetaZFC.SetTheory.Ideal.ClubLimits

/-! # Bounded traces and accumulation points of an internal test

The inverse rank map of the test is a cofinal increasing sequence.
Its length and its supremum therefore have the same cofinality.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w d κ γ X E j : M.Domain}

theoremₛ test_cofinality (go : M.IsOrdinal γ) (sub : M.MemberSubset X γ)
    (acc : Oc_acc_d X γ) (ot : OfType I X κ) (cf : M.IsCofinality I d κ) :
    M.IsCofinality I d γ := by
  have lim := acc.limit_l go
  obtain_dep ⟨r,rank⟩ := ot
  obtain_dep ⟨s,bij,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I rank.2.1
  have fn := bij.1.1
  have seq : M.IsOrdinalValuedSequence I s κ :=
    ⟨⟨rank.1,fn.1,fn.2.1⟩,fun _ _ x h => go.mem (sub x (fn.output_mem_of_pairMember h))⟩
  have ran : M.IsRangeOf I X s := fun x =>
    ⟨fun h => (bij.2 x h).imp fun _ e => e.2,fun ⟨_,e⟩ => fn.output_mem_of_pairMember e⟩
  have un : M.IsUnionOf γ X := by
    intro a
    refine ⟨fun ag => ?_,fun ⟨x,h,ax⟩ => go.transitive x (sub x h) a ax⟩
    obtain_dep ⟨x,_,ax,h⟩ := acc.2 a ag
    exact ⟨x,h,ax⟩
  have cof : M.IsCofinalNondecreasingOrdinalSequence I s κ γ := by
    refine ⟨lim,⟨seq,?_⟩,⟨go,seq,X,ran,un⟩,fun _ _ v h =>
      sub v (fn.output_mem_of_pairMember h)⟩
    intro i _ j _ ij x y ix jy
    exact Or.inr ((Jensen.Square.rank_lt_iff Z rank
      ((inv j y).mp jy) ((inv i x).mp ix)).mpr ij)
  obtain_dep ⟨e,ce⟩ := ZF.cofinality_exists_l I Z lim
  have same := cof.cofinality_eq_lengthCofinality Z I cf ce
  exact same.symm ▸ ce

theoremₛ test_trace (go : M.IsOrdinal γ) (sub : M.MemberSubset X γ)
    (acc : Oc_acc_d X γ) (ot : OfType I X κ) (jg : M.mem j γ) :
    ∃ U, (∀ x, M.mem x U ↔ M.mem x X ∧ M.mem x j) ∧ Below I U κ := by
  obtain_dep ⟨r,rank⟩ := ot
  obtain_dep ⟨a,ag,ja,ax⟩ := acc.2 j jg
  obtain_dep ⟨i,ik,ai⟩ := rank.2.1.1.1.2.2 a ax
  obtainₛ B, cut := ⟪x ∈ X | x ∈ a⟫ via Z
  have ba : M.MemberSubset B a := fun x h => ((cut x).mp h).2
  obtain_dep ⟨σ,s,small⟩ := or_subset_rank_l I Z (go.mem ag) ba
  have eq := Jensen.Square.rank_trace Z (go.mem ag) rank small cut ai
  obtainₛ U, trace := ⟪x ∈ X | x ∈ j⟫ via Z
  have ub : M.MemberSubset U B := by
    intro x h
    obtain ⟨xx,xj⟩ := (trace x).mp h
    exact (cut x).mpr ⟨xx,(go.mem (sub a ax)).transitive j ja x xj⟩
  exact ⟨U,trace,i,ik,transLE C (subset_le C ub)
    (eq ▸ (show M.CardinalLessOrEqual I B σ from ⟨s,small.2.1.1⟩))⟩

theoremₛ acc_between (hw : M.IsOmega w) (wd : M.mem w d) (cf : M.IsCofinality I d γ)
    (acc : Oc_acc_d E γ) {a : M.Domain} (ag : M.mem a γ) :
    ∃ j, M.mem j γ ∧ M.mem a j ∧ Oc_acc_d E j := by
  obtainₛ D, cut := ⟪x ∈ E | x ∈ γ⟫ via Z
  have dg : M.MemberSubset D γ := fun x h => ((cut x).mp h).2
  have un : Oc_unbounded_d γ D := by
    intro x xg
    obtain_dep ⟨y,yg,xy,ye⟩ := acc.2 x xg
    exact ⟨y,(cut y).mpr ⟨ye,yg⟩,xy⟩
  obtain_dep ⟨j,jg,aj,h,_⟩ := oc_common_acc_l I Z hw wd cf dg dg un un ag
  refine ⟨j,jg,aj,?_,?_⟩
  · obtain_dep ⟨x,xj,xd⟩ := h.1
    exact ⟨x,xj,((cut x).mp xd).1⟩
  intro x xj
  obtain_dep ⟨y,yj,xy,yd⟩ := h.2 x xj
  exact ⟨y,yj,xy,((cut y).mp yd).1⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
