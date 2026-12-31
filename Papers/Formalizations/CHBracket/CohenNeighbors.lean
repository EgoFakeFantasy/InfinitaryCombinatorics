import Formalizations.CHBracket.AlternatingRule

/-!
# Finite incidence at a fixed vertex

A record in a condition determines at most one neighbor of a given
vertex, even when the edge is read without regard to orientation.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Cohen
open Object CountableModels.SetForcing
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open YesMetaZFC.SetTheory.Pmax.Prep
variable {w k c J o l b p q r s t u v x y z i j n m a d P F G H U V W I D L T E Y₀ X₀ : S.Domain}


set_predicate Neighbor_d / neighbor_m (i v j) in S :=
  ⟪∃ x a m y, kpair0_sat_l(v,x,y) ∧ kpair0_sat_l(x,a,m) ∧
    (kpair0_sat_l(a,i,j) ∨ kpair0_sat_l(a,j,i))⟫

set_predicate Touch_d / touch_m (p i j) in S :=
  ⟪∃ v ∈ p, Neighbor_d(i,v,j)⟫

theorem Neighbor_d.unique (a : Neighbor_d (S := S) i v j) (b : Neighbor_d (S := S) i v t) :
    j = t := by
  obtain ⟨x,e,m,y,h,k,a⟩ := a
  obtain ⟨u,f,n,z,r,s,b⟩ := b
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S h r
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S k s
  rcases a with a | a <;> rcases b with b | b <;>
    obtain ⟨l,r⟩ := kpair_injective_l S a b
  · exact r
  · exact r.trans l
  · exact l.trans r
  exact l

theorem Touch_d.flip (a : Touch_d (S := S) p i j) : Touch_d (S := S) p j i := by
  obtain ⟨v,m,x,e,n,y,h,k,t⟩ := a
  exact ⟨v,m,x,e,n,y,h,k,t.symm⟩

theorem Touch_d.up (a : Touch_d (S := S) p i j) (s : S.MemberSubset p q) :
    Touch_d (S := S) q i j := by
  obtain ⟨v,h,t⟩ := a
  exact ⟨v,s v h,t⟩

include Z in
theoremₛ neighbors (hw : S.IsOmega w) (fp : Finite_d pairs w p) (A i : S.Domain) :
    ∃ Y, Finite_d pairs w Y ∧
      ∀ j, S.mem j A → (i = j ∨ Touch_d (S := S) p i j) → S.mem j Y := by
  obtainₛ D, d := ⟪v ∈ p | ∃ j ∈ A, neighbor_sat_l(i,v,j)⟫
  obtainₛ X, t := ⟪j ∈ A | touch_sat_l(p,i,j)⟫
  obtain ⟨Y,u⟩ := KP.exists_insert kp X i
  refine ⟨Y,ZF.finite_insert_l pairs zf hw ?_ u,?_⟩
  · have fd := ZF.finite_subset_l pairs zf fp (Y := D) (fun _ h => ((d _).mp h).1)
    let ρ := (Definable.nilEnv i).push i
    let φ : BinarySchema 1 := {
      code := closedₛ neighbor_m (.bound 2) (.bound 1) .newest }
    have read v j : φ.denote ρ v j ↔ Neighbor_d (S := S) i v j :=
      readₛ neighbor_sat_l Z.1 ((ρ.push v).push j) (.bound 2) (.bound 1) .newest
    apply ZF.finite_defined_image_l pairs zf hw fd φ ρ
    · intro v h
      obtain ⟨_,j,_,r⟩ := (d v).mp h
      exact ⟨_,(read v j).mpr r⟩
    · exact fun v _ j j' a b => Neighbor_d.unique ((read _ _).mp a) ((read _ _).mp b)
    intro j
    rw [t]
    constructor
    · rintro ⟨m,v,h,r⟩
      exact ⟨v,(d v).mpr ⟨h,j,m,r⟩,(read _ _).mpr r⟩
    rintro ⟨v,h,r⟩
    obtain ⟨m,j',a,f⟩ := (d v).mp h
    have b := (read _ _).mp r
    exact ⟨Neighbor_d.unique f b ▸ a,v,m,b⟩
  intro j h e
  exact (u j).mpr (e.elim (fun r => .inr r.symm) fun m => .inl ((t _).mpr ⟨h,m⟩))

end Cohen
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
