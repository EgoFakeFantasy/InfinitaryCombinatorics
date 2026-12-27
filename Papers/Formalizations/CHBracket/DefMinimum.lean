import Formalizations.CHBracket.DefSchemas

/-!
# Selecting a witness by an internal well-order

After collection it suffices to search along an ordinal. The
condition that no earlier entry works is still first order.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower
variable {W : World} {n m : ℕ}

namespace DefRel

def least (P : Vars W 2 → Prop) (A G : Val W) (ρ : Vars W 2) : Prop :=
  P ρ ∧ ∃ i : Val W, i.val ∈ A.val ∧ i.val.pair (ρ 0).val ∈ G.val ∧
    ¬ ∃ j : Val W, j.val ∈ i.val ∧
      ∃ z : Val W, j.val.pair z.val ∈ G.val ∧ P ![z,ρ 1]

theorem least_def {P : Vars W 2 → Prop} (h : DefRel W P) (A G : Val W) :
    DefRel W (least P A G) := by
  have u := (edge (n := 5) 1 0 G).both (h.pull ![0,4])
  have t := ((mem (n := 4) 0 1).both u.existsE).existsE.neg
  have d := h.both (((belongs 0 A).both ((edge 0 1 G).both t)).existsE)
  refine d.congr fun ρ => ?_
  apply and_congr_right'
  refine exists_congr fun i => and_congr_right' (and_congr_right' (not_congr ?_))
  refine exists_congr fun j => and_congr_right' ?_
  refine exists_congr fun z => and_congr_right' ?_
  apply iff_of_eq
  apply congrArg P
  funext k
  fin_cases k <;> rfl

theorem least_exists {P : Vars W 2 → Prop} {A G : Val W} (o : A.val.IsOrdinal)
    {B : Z} (e : ↥A.val ≃ ↥B) (g : G.val = Matching.table e)
    (x : Val W) (a : ∃ y : Val W, y.val ∈ B ∧ P ![y,x]) :
    ∃ y, P ![y,x] ∧ ∀ z, least P A G ![z,x] ↔ y = z := by
  let I := {i : Z | i ∈ A.val ∧ ∃ z : Val W, i.pair z.val ∈ G.val ∧ P ![z,x]}
  have ne : I.Nonempty := by
    obtain ⟨y,r,t⟩ := a
    obtain ⟨j,w⟩ := e.surjective ⟨y.val,r⟩
    exact ⟨j.val,j.property,y,g.symm ▸ (Matching.edge e j _).mpr (congrArg Subtype.val w),t⟩
  obtain ⟨i,⟨hi,y,l,t⟩,q⟩ := ZFSet.mem_wf.has_min I ne
  have first : least P A G ![y,x] := by
    refine ⟨t,⟨_,World.down A.property hi⟩,hi,l,?_⟩
    rintro ⟨j,m,z,hw,p⟩
    exact q j.val ⟨o.isTransitive.subset_of_mem hi m,z,hw,p⟩ m
  refine ⟨y,t,fun z => ⟨?_,fun u => u ▸ first⟩⟩
  rintro ⟨p,j,hj,r,d⟩
  rcases (o.mem hi).mem_trichotomous (o.mem hj) with u|u|u
  · exact (d ⟨⟨_,World.down A.property hi⟩,u,y,l,t⟩).elim
  · rw [g] at r l
    have a₁ := (Matching.edge e ⟨i,hi⟩ y.val).mp l
    have a₂ := (Matching.edge e ⟨j.val,hj⟩ z.val).mp r
    have same : (⟨i,hi⟩ : ↥A.val) = ⟨j.val,hj⟩ := Subtype.ext u
    rw [same] at a₁
    exact Subtype.ext (a₁.symm.trans a₂)
  exact (q _ ⟨hj,z,r,p⟩ u).elim

end DefRel

end InternalPower

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
