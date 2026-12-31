import Formalizations.CHBracket.HullShort
import Formalizations.CHBracket.PoolSmall

/-!
# Combining binary closure requirements

Each rule is an actual ternary relation in the ambient model. Its
outputs on any κ-sized argument set must be covered by at most κ points.
Finite conjunctions are obtained by taking the union of the rules.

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

namespace Measurables
open YesMetaZFC.SetTheory.LargeCardinal
open InfinitaryCombinatorics.CountableSupport (pairing)
open Alternating Alternating.Pool
variable {S : Structure.{1}} {κ U D J w A B R F E H T L K G Q N X Y V W P C O
  a b c d e f g h i j k l m n p q r s t u v x y z η μ χ δ ν α β γ : S.Domain}

set_predicate Outputs_d / hullOutputs_m (R A B) in S :=
  ⟪∀ x ∈ A, ∀ y ∈ A, ∀ z, triple_sat_l(R,x,y,z) → z ∈ B⟫

variable (M : Scale (S := S) κ)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ

def Affordable (X R : S.Domain) : Prop :=
  ∀ A, S.MemberSubset A X → size A κ →
    ∃ B, S.MemberSubset B X ∧ size B κ ∧ Outputs_d (S := S) R A B

def Enforce (X : S.Domain) (p : S.Domain → Prop) : Prop :=
  ∃ R, Affordable M X R ∧
    ∀ N, S.MemberSubset N X → Outputs_d (S := S) R N N → p N

namespace Enforce
variable {M} {p q : S.Domain → Prop}

theorem mono (t : Enforce M X p) (f : ∀ N, S.MemberSubset N X → p N → q N) : Enforce M X q := by
  obtain ⟨R,r,u⟩ := t
  exact ⟨R,r,fun N n s => f _ n (u N n s)⟩

theorem both (a : Enforce M X p) (b : Enforce M X q) :
    Enforce M X (fun N => p N ∧ q N) := by
  obtain ⟨F,r,h⟩ := a
  obtain ⟨G,s,k⟩ := b
  obtain ⟨R,t⟩ := union_two M.kp F G
  refine ⟨R,?_,fun N n u => ⟨h _ n ?_,k _ n ?_⟩⟩
  · intro A sub small
    obtain ⟨B,m,l,e⟩ := r A sub small
    obtain ⟨C,d,w,f⟩ := s A sub small
    obtain ⟨D,y,j⟩ := M.binary l w
    refine ⟨D,fun _ x => ((j _).mp x).elim (m _) (d _),y,?_⟩
    rintro x xa y ya z ⟨p,g,i,c,o⟩
    exact (j _).mpr (((t _).mp o).imp (fun u => e _ xa _ ya _ ⟨p,g,i,c,u⟩)
      (fun u => f _ xa _ ya _ ⟨p,g,i,c,u⟩))
  · rintro x xa y ya z ⟨p,g,i,c,o⟩
    exact u _ xa _ ya _ ⟨p,g,i,c,(t _).mpr (.inl o)⟩
  rintro x xa y ya z ⟨p,g,i,c,o⟩
  exact u _ xa _ ya _ ⟨p,g,i,c,(t _).mpr (.inr o)⟩

end Enforce

include M in
theorem graph_budget (prod : S.IsCartesianProduct I P X X) (f : S.IsSetFunctionFromTo I F P X) :
    Affordable M X F := by
  intro A sub a
  obtain ⟨Q,q,b⟩ := M.square a
  have le : S.MemberSubset Q P := by
    intro v hv
    obtain ⟨x,hx,y,hy,p⟩ := (q v).mp hv
    exact (prod v).mpr ⟨x,sub _ hx,y,sub _ hy,p⟩
  obtain ⟨g,u⟩ := ZF.exists_restriction M.zf I F Q
  obtain ⟨B,d,r,e⟩ := Pool.range_small M.zfc M.ord b (u.isSetFunctionFromTo f le)
  refine ⟨B,d,r,?_⟩
  rintro x hx y hy z ⟨p,t,m⟩
  exact (e _).mpr ⟨p,(u.2 _ _).mpr ⟨(q _).mpr ⟨x,hx,y,hy,t⟩,m⟩⟩

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
