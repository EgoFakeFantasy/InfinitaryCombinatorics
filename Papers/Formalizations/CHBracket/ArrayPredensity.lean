import Formalizations.CHBracket.ArrayFusion

/-!
# Every level is predense below the fused condition

The join is used in the live quotient, so the stronger witness
remains compatible with the original generic filter.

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

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

def Joins (τ : TailSystem π) :=
  ∀ {p q r}, S.mem p τ.Q → S.mem q τ.Q → S.mem r τ.Q → π.Join q r p →
    Cuts.Join_d (S := S) τ.Q π.R q r p

set_predicate Hit_d / arrayHit_m (R Q T l q) in S :=
  ⟪∃ s ∈ Q, rd_entry0_sat_l(s,q,R) ∧ ∃ y r, arrayNode_sat_l(T,l,y,r) ∧ rd_entry0_sat_l(s,r,R)⟫

set_predicate Reachable_d / arrayReachable_m (B R Q T l n) in S :=
  ⟪∀ x, x ⊆ n → ∀ p, arrayMerge_sat_l(B,R,T,l,n,x,p) → ∀ q ∈ Q,
    rd_entry0_sat_l(q,p,R) → Hit_d(R,Q,T,l,q)⟫

set_predicate Realizes_d / arrayRealizes_m (w R Q T p) in S :=
  ⟪p ∈ Q ∧ ∀ l ∈ w, ∀ q ∈ Q, rd_entry0_sat_l(q,p,R) → Hit_d(R,Q,T,l,q)⟫

abbrev Realizes (τ : TailSystem π) (w T p) := Realizes_d (S := S) w π.R τ.Q T p

theorem hit_above (τ : TailSystem π) (hp : S.mem p τ.Q) (hq : S.mem q τ.Q)
    (l' : π.Le q p) (h : Hit_d (S := S) π.R τ.Q T l q) :
    Hit_d (S := S) π.R τ.Q T l p := by
  obtain ⟨s,hs,e,u⟩ := h
  exact ⟨s,hs,π.trans (τ.has hs) (τ.has hq) (τ.has hp) e l',u⟩

namespace SplittingTree
variable (v₀ : SplittingTree τ g₀ K T)
include v₀

theorem reachable (comb : π.Combines) (joins : Joins τ)
    (hl : S.mem l w) (nl : n = l ∨ S.mem n l) :
    Reachable_d (S := S) π.B π.R τ.Q T l n := by
  have zf' := ZFC.models_zf_l π.z
  let B := π.B
  let R := π.R
  let Q := τ.Q
  obtainₛ X,u := ⟪r ∈ l | ¬ arrayReachable_sat_l(B,R,Q,T,l,r)⟫
  refine backward π.z v₀.omega hl (Reachable_d (S := S) B R Q T l) ⟨_,u⟩ ?_ ?_ nl
  · intro x sx p a q hq qp
    exact ⟨q,hq,π.refl (τ.has hq),x,p,v₀.leaf_value hl sx a,qp⟩
  intro i j il hj sc d x sx p a q hq qp
  obtain ⟨k,_,e⟩ := v₀.schedule.1.2.1 _ (v₀.ordinal.transitive _ hl _ il)
  have jl := v₀.after hl il hj sc
  obtain ⟨y,sy,b,ny⟩ := add_bit π.z sc sx
  have xj : S.MemberSubset x j := fun _ c => succ_sub sc _ (sx _ c)
  obtain ⟨r,s,c,g,_,f⟩ := v₀.merge_children comb hl hj jl sc e b sy ny a
  have o := joins (v₀.merge_live hl (.inr il) sx a) (v₀.merge_live hl jl xj c)
    (v₀.merge_live hl jl sy g) f
  obtain ⟨t,ht,tq,v⟩ := o.1.2.2.2 _ hq qp
  refine hit_above τ hq ht tq ?_
  rcases v with v|v
  · exact d _ xj _ c _ ht v
  exact d _ sy _ g _ ht v

theorem realize (comb : π.Combines) (joins : Joins τ) (fusion : τ.Fusion g₀)
    (emp : ∀ z, ¬ S.mem z a) (start : Node_d (S := S) T a a p) :
    ∃ r, Realizes τ w T r ∧ π.Le r p := by
  obtain ⟨r,hr,rp,b⟩ := v₀.fuse comb fusion emp start
  refine ⟨r,⟨hr,?_⟩,rp⟩
  intro l hl q hq qr
  obtain ⟨s,c⟩ := v₀.aggregate comb hl
  obtain ⟨v,hv,vq,vs⟩ := τ.refines (v₀.live_aggregate hl c) hr (b _ hl _ c) _ hq qr
  exact hit_above τ hq hv vq (v₀.reachable comb joins hl (v₀.bottom hl emp)
    _ (fun _ h => h) _ (aggregate_at emp c) _ hv vs)

end SplittingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
