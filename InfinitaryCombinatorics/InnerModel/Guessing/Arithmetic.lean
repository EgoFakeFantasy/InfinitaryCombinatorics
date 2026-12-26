import InfinitaryCombinatorics.InnerModel.Guessing.Principle
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # Comparing internal ordinals and their cardinals

All injections and bijections in the comparisons are sets in the model.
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
variable {w ρ a b μ : M.Domain}
include C

theoremₛ card_subset (cr : M.IsCardinal I ρ) (ao : M.IsOrdinal a)
    (le : M.CardinalLessOrEqual I ρ a) : M.MemberSubset ρ a := by
  rcases KP.ordinal_trichotomy_l k cr.1 ao with e | h | h
  · exact e ▸ fun _ m => m
  · exact ao.transitive ρ h
  exact (ZF.cardinal_not_le_member_l I Z cr h le).elim

theoremₛ card_eq (ca : M.IsCardinal I a) (cb : M.IsCardinal I b)
    (ab : M.CardinalLessOrEqual I a b) (ba : M.CardinalLessOrEqual I b a) : a = b := by
  rcases KP.ordinal_trichotomy_l k ca.1 cb.1 with e | h | h
  · exact e
  · exact (ZF.cardinal_not_le_member_l I Z cb h ba).elim
  exact (ZF.cardinal_not_le_member_l I Z ca h ab).elim

theoremₛ lt_bound (cm : M.IsCardinal I μ) (ao : M.IsOrdinal a)
    (bm : M.mem b μ) (le : M.CardinalLessOrEqual I a b) : M.mem a μ := by
  rcases KP.ordinal_trichotomy_l k cm.1 ao with e | h | h
  · exact (ZF.cardinal_not_le_member_l I Z cm bm (e.symm ▸ le)).elim
  · exact (ZF.cardinal_not_le_member_l I Z cm bm
      (transLE C (subset_le C (ao.transitive μ h)) le)).elim
  exact h

theoremₛ max2 (mo : M.IsOrdinal μ) (am : M.mem a μ) (bm : M.mem b μ) :
    ∃ x, M.mem x μ ∧ M.MemberSubset a x ∧ M.MemberSubset b x := by
  rcases KP.ordinal_trichotomy_l k (mo.mem am) (mo.mem bm) with e | h | h
  · subst b
    exact ⟨a,am,fun _ m => m,fun _ m => m⟩
  · exact ⟨b,bm,(mo.mem bm).transitive a h,fun _ m => m⟩
  exact ⟨a,am,fun _ m => m,(mo.mem am).transitive b h⟩

theoremₛ inf_limit (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w ρ) :
    M.IsLimitOrdinal ρ :=
  ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf

theoremₛ above_two (mo : M.IsOrdinal μ) {E : M.Domain}
    (acc : Oc_acc_d (M := M) E μ) (am : M.mem a μ) (bm : M.mem b μ) :
    ∃ x, M.mem x μ ∧ M.mem a x ∧ M.mem b x ∧ M.mem x E := by
  rcases KP.ordinal_trichotomy_l k (mo.mem am) (mo.mem bm) with e | h | h
  · subst b
    obtain_dep ⟨x,xm,ax,xe⟩ := acc.2 a am
    exact ⟨x,xm,ax,ax,xe⟩
  · obtain_dep ⟨x,xm,bx,xe⟩ := acc.2 b bm
    exact ⟨x,xm,(mo.mem xm).transitive b bx a h,bx,xe⟩
  obtain_dep ⟨x,xm,ax,xe⟩ := acc.2 a am
  exact ⟨x,xm,ax,(mo.mem xm).transitive a ax b h,xe⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
