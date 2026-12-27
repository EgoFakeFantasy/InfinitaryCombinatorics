import InfinitaryCombinatorics.Constructible.MorassTwoBranchEquivalence

/-! # First differences in a constructible tower

The width is bounded by a regular uncountable cardinal of L.
All readings concern the maps of this particular tower.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
namespace Universe

variable {κ : Ordinal.{u}} {D U j : (L.{u}).Domain}

theorem tower_branches_in_L_iff (top : TowerAt_d (pairs innerZF) (inner.val κ) D U j) :
    BranchAction_d D U j ↔ inner.ReadsBranches D U j := by
  obtain ⟨_,_,_,v,_⟩ := top
  exact Ordinals.branches_iff (v.upper (inner.ordinal κ))
    v.2.2.2.2.2.1.predecessor_mem v.2.2.2.1

theorem tower_branches_in_L (base : RegularInL κ)
    (top : TowerAt_d (pairs innerZF) (inner.val κ) D U j) : inner.ReadsBranches D U j :=
  (tower_branches_in_L_iff top).mp (top.branch_action base.base)

end Universe
end InfinitaryCombinatorics.Constructible
