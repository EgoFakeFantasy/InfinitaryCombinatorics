import Formalizations.CHBracket.HullRequests

/-!
# One step of the closed chain

The larger step contains all required outputs and every short subset
of the old step belonging to the carrier. For a distinguished hereditary
part of the carrier the rules can also require downward closure.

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

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Next_d / hullNext_m (κ X R A B) in S using I :=
  ⟪A ⊆ B ∧ hullOutputs_sat_l(R,A,B) ∧ ∀ Y ∈ X, Y ⊆ A → smallSet_sat_l(κ,Y) → Y ∈ B⟫

variable (M : Scale (S := S) κ)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
include M

theorem downward (sub : S.MemberSubset H X) (tr : S.TransitiveSet H)
    (small : ∀ x, S.mem x H → size x κ) :
    Enforce M X (fun N => ∀ x, S.mem x N → S.mem x H → S.MemberSubset x N) := by
  have z := M.zf
  obtain ⟨P,t⟩ := KP.kprod_exists_l M.kp X X
  obtain ⟨B,b⟩ := KP.kprod_exists_l M.kp P X
  obtainₛ R, r := ⟪u ∈ B | ∃ p z, kpair0_sat_l(u,p,z) ∧
    ∃ x y, kpair0_sat_l(p,x,y) ∧ x ∈ H ∧ z ∈ x⟫
  have e := (cut_table M.kp (A := P) (B := X) (P := B) b r).2
  refine ⟨R,?_,?_⟩
  · intro A _ a
    obtainₛ C, d := ⟪x ∈ A | x ∈ H⟫
    obtain ⟨U,m,q⟩ := M.join (M.sub (B := A) (fun x h => ((d x).mp h).1) a)
      (fun x h => small _ ((d _).mp h).2)
    refine ⟨U,?_,m,?_⟩
    · intro y hy
      obtain ⟨x,h,l⟩ := (q _).mp hy
      exact sub _ (tr _ ((d _).mp h).2 _ l)
    rintro x hx y _ z ⟨p,h,v⟩
    obtain ⟨_,_,x',y',g,j,k⟩ := (e _ _).mp v
    obtain ⟨rfl,rfl⟩ := kpair_injective_l S h g
    exact (q _).mpr ⟨x,(d _).mpr ⟨hx,j⟩,k⟩
  intro N n s x hx m y hy
  obtain ⟨p,h⟩ := (pairing M.zfc).total x x
  exact s _ hx _ hx _ ⟨p,h,(e _ _).mpr
    ⟨(t _).mpr ⟨x,n _ hx,x,n _ hx,h⟩,sub _ (tr _ m _ hy),x,x,h,m,hy⟩⟩

theorem advance (r : Affordable M X R) (a : S.MemberSubset A X) (b : size A κ) :
    ∃ B, S.MemberSubset B X ∧ size B κ ∧ Next_d I κ X R A B := by
  have z := M.zf
  obtainₛ T, e := ⟪Y ∈ X | Y ⊆ A ∧ smallSet_sat_l(κ,Y)⟫ using (pairing M.zfc)
  have t := M.short_family b (X := T) (fun _ m => ((e _).mp m).2)
  obtain ⟨L,l,d,h⟩ := r _ a b
  obtain ⟨C,c,s⟩ := M.binary d t
  obtain ⟨B,u,k⟩ := M.binary b c
  refine ⟨B,?_,u,fun _ m => (k _).mpr (.inl m),?_,?_⟩
  · intro y m
    rcases (k _).mp m with m|m
    · exact a _ m
    exact ((s _).mp m).elim (l _) (fun q => ((e _).mp q).1)
  · exact fun _ i _ j _ v => (k _).mpr (.inr ((s _).mpr (.inl (h _ i _ j _ v))))
  exact fun _ m x y => (k _).mpr (.inr ((s _).mpr (.inr ((e _).mpr ⟨m,x,y⟩))))

theorem advance_sub (e : S.MemberSubset B A) (h : Next_d I κ X R A C) : Next_d I κ X R B C :=
  ⟨fun _ b => h.1 _ (e _ b),fun _ b _ c => h.2.1 _ (e _ b) _ (e _ c),
    fun _ m s => h.2.2 _ m (fun _ u => e _ (s _ u))⟩

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
