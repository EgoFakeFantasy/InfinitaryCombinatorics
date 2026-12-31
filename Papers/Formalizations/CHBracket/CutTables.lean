import Formalizations.CHBracket.CutSystem
import Formalizations.CHBracket.LiftedProduct

/-!
# Coding the entire product and marked map at once

Membership, order and both families of levels are sets in the ground.
The marked map uses the actual graph of σ in that same model.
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

namespace Lifted
variable (T : Lifted S κ w) {i j p q r a b c : S.Domain}

structure Tables (T : Lifted S κ w) where
  J : S.Domain
  D : S.Domain
  V : S.Domain
  E : S.Domain
  F : S.Domain
  H : S.Domain
  scope : ∀ i, S.mem i J ↔ T.Window i
  car : ∀ d, S.mem d D ↔ ∃ r s, KPair_d S d r s ∧ T.Product T.κ₁ r s
  order : ∀ {d e r s x y}, S.mem d D → S.mem e D → KPair_d S d r s → KPair_d S e x y →
    (Rd_entry_d d e V ↔ T.first.Le r x ∧ T.first.Le s y)
  domain : ∀ {i d r s}, S.mem i J → S.mem d D → KPair_d S d r s →
    (Rd_entry_d i d E ↔ T.Product i r s)
  codomain : ∀ {i p}, S.mem i J → T.second.Has p →
    (Rd_entry_d i p F ↔ T.second.Level (T.σ i) p)
  fn : Fn0_d D T.second.B H
  maps : ∀ {d r s p}, S.mem d D → KPair_d S d r s → (Rd_entry_d d p H ↔ T.Hat r s p)

theorem interval : ∃ J, ∀ i, S.mem i J ↔ T.Window i := by
  have Z := T.W.zf
  let k := T.κ₁
  obtainₛ X, h := ⟪succₛ(k)⟫
  obtainₛ J, j := ⟪i ∈ X | window_sat_l(κ,k,i)⟫
  refine ⟨J,fun i => (j i).trans ⟨And.right,fun u => ⟨?_,u⟩⟩⟩
  exact (h i).mpr (u.2.symm.imp_right fun e x => by rw [e])

theorem carrier : ∃ D, ∀ d, S.mem d D ↔ ∃ r s, KPair_d S d r s ∧ T.Product T.κ₁ r s := by
  have Z := T.W.zf
  let B := T.first.B
  let R := T.first.R
  let L := T.first.L
  let k := T.κ₁
  obtain ⟨X,t⟩ := KP.kprod_exists_l T.W.kp B B
  obtainₛ D, h := ⟪d ∈ X | ∃ r s, kpair_sat_l(d,r,s) ∧ product_sat_l(k,B,R,L,κ,k,r,s)⟫
  refine ⟨D,fun d => (h d).trans ⟨And.right,fun u => ⟨?_,u⟩⟩⟩
  obtain ⟨r,s,a,b⟩ := u
  exact (t d).mpr ⟨_,b.1,_,b.2.1.1,a⟩

theorem tables : Nonempty T.Tables := by
  have Z := T.W.zf
  let I := kp_pair_l T.W.kp
  let B := T.first.B
  let R := T.first.R
  let L := T.first.L
  let k := T.κ₁
  let C := T.second.B
  let W := T.second.R
  let N := T.second.L
  let l := T.κ₂
  obtain ⟨J,jt⟩ := T.interval
  obtain ⟨D,dt⟩ := T.carrier
  obtain ⟨G,gg,σg⟩ := T.graph
  obtainₛ V, _vr, vt := ⟪d, e ∈ D | ∃ r s x y, kpair_sat_l(d,r,s) ∧ kpair_sat_l(e,x,y) ∧
    rd_entry0_sat_l(r,x,R) ∧ rd_entry0_sat_l(s,y,R)⟫ using I
  obtain ⟨A,ja⟩ := union_two T.W.kp J D
  obtainₛ E, _er, et := ⟪i, d ∈ A | ∃ r s, kpair_sat_l(d,r,s) ∧ product_sat_l(k,B,R,L,κ,i,r,s)⟫ using I
  obtain ⟨Y,jy⟩ := union_two T.W.kp J C
  obtainₛ F, _fr, ft := ⟪i, p ∈ Y | ∃ a, rd_entry0_sat_l(i,a,G) ∧ level_sat_l(l,C,N,a,p)⟫ using I
  obtainₛ H, fn, ht := ⟪d ∈ D ↦ p ∈ C | ∃ r s a, kpair_sat_l(d,r,s) ∧
    rd_entry0_sat_l(s,a,G) ∧ meet_sat_l(C,W,a,r,p)⟫ using I
  case total =>
    intro d m
    obtain ⟨r,s,e,t⟩ := (dt _).mp m
    obtain ⟨p,h⟩ := T.hat t
    exact ⟨p,r,s,_,e,(σg _ (T.A.image_down (T.first.small t.2.1.1)) _).mpr rfl,h⟩
  case bound =>
    rintro _ _ _ ⟨_,_,_,_,_,h⟩
    exact h.1
  case unique =>
    rintro d _ p q ⟨r,s,a,t,h,x⟩ ⟨r',s',a',u,g,y⟩
    obtain ⟨rfl,rfl⟩ := I.injective t u
    have e := (fn0_function_l T.W.kp gg).1.2 _ _ _ h g
    subst a'
    exact T.second.meet_unique x y
  refine ⟨⟨J,D,V,E,F,H,jt,dt,?_,?_,?_,fn0_of_function_l T.W.kp fn,?_⟩⟩
  · intro d e r s x y m n p q
    refine (vt _ _).trans ⟨?_,fun u => ⟨m,n,r,s,x,y,p,q,u⟩⟩
    rintro ⟨_,_,_,_,_,_,a,b,c⟩
    obtain ⟨rfl,rfl⟩ := I.injective p a
    obtain ⟨rfl,rfl⟩ := I.injective q b
    exact c
  · intro i d r s m n p
    refine (et _ _).trans ⟨?_,fun u => ⟨(ja _).mpr (.inl m),(ja _).mpr (.inr n),r,s,p,u⟩⟩
    rintro ⟨_,_,_,_,a,c⟩
    obtain ⟨rfl,rfl⟩ := I.injective p a
    exact c
  · intro i p m n
    have t := σg i (T.inside ((jt _).mp m).2)
    refine (ft _ _).trans ⟨?_,fun u => ⟨(jy _).mpr (.inl m),(jy _).mpr (.inr n),_,(t _).mpr rfl,u⟩⟩
    rintro ⟨_,_,a,h,l'⟩
    exact ((t _).mp h).symm ▸ l'
  intro d r s p m e
  obtain ⟨x,y,u,t⟩ := (dt _).mp m
  obtain ⟨rfl,rfl⟩ := I.injective e u
  have f := σg _ (T.A.image_down (T.first.small t.2.1.1))
  refine (ht _ _).trans ⟨?_,fun h => ⟨m,r,s,_,e,(f _).mpr rfl,h⟩⟩
  rintro ⟨_,_,_,a,b,c,l'⟩
  obtain ⟨rfl,rfl⟩ := I.injective e b
  rw [Hat,(f _).mp c]
  exact l'

end Lifted
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
