import Formalizations.CHBracket.AlternatingDense

/-!
# Reading a surjection in a further extension

The representing filter H belongs to the larger model. Its union
there is a function, by directedness over the smaller model and
transitivity of the image. No second quotient or comparison of
quotients with an externally transitive universe is needed.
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

variable {N : Structure.{1}} (z : N.Models ZFC)
variable {ω X Y Q R : S.Domain} {H : N.Domain}
include Z z

theoremₛ collapse_union (hw : S.IsOmega ω) (pos : Coll_spec_d pairs ω X Y Q R)
    (large : ¬ S.CardinalLessOrEqual pairs X ω) (ny : ∃ y, S.mem y Y)
    (j : S.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, S.mem c a ∧ j c = y)
    (sub : N.MemberSubset H (j Q)) (gen : Generic_d S Q R Q (fun q => N.mem (j q) H)) :
    ∃ F, N.IsSetFunctionFromTo (pairing z) F (j X) (j Y) ∧
      N.IsSetSurjectiveOnto (pairing z) F (j X) (j Y) := by
  obtain ⟨F,un⟩ := KP.exists_union (ZF.modelsKP (ZFC.models_zf_l z)) H
  have mem := @image_member_l S N j inj full
  have fromOld {t} (ht : N.mem t F) :
      ∃ p, N.mem (j p) H ∧ ∃ s, S.mem s p ∧ j s = t := by
    obtain ⟨q,hq,m⟩ := (un t).mp ht
    obtain ⟨p,_,rfl⟩ := (full Q q).mp (sub q hq)
    exact ⟨p,hq,(full p t).mp m⟩
  have cp {p} (hp : N.mem (j p) H) := (pos.1 p).mp (gen.proper p hp).1
  have origin {x y} (xy : Entry_d N x y F) :
      ∃ p, N.mem (j p) H ∧ ∃ a b, Entry_d S a b p ∧ j a = x ∧ j b = y := by
    obtain ⟨t,r,ht⟩ := xy
    obtain ⟨p,hp,s,sp,rfl⟩ := fromOld ht
    obtain ⟨a,b,k⟩ := (cp hp).1.1 s sp
    exact ⟨p,hp,a,b,⟨s,k,sp⟩,kpair_injective_l N (image_kpair_l j full k) r⟩
  have liftPair {p a b} (hp : N.mem (j p) H) (ab : Entry_d S a b p) : Entry_d N (j a) (j b) F := by
    obtain ⟨s,k,m⟩ := ab
    exact ⟨j s,image_kpair_l j full k,(un _).mpr ⟨j p,hp,mem.mpr m⟩⟩
  have total (x) (hx : N.mem x (j X)) : ∃ y, N.mem y (j Y) ∧ Entry_d N x y F := by
    obtain ⟨a,ha,rfl⟩ := (full X x).mp hx
    obtain ⟨p,hp,b,e⟩ := inputs Z hw pos gen ny ha
    exact ⟨j b,mem.mpr ((cp hp).2.1 a b e).2,liftPair hp e⟩
  refine ⟨F,⟨⟨?_,?_⟩,?_,total⟩,?_⟩
  · intro t ht
    obtain ⟨p,hp,s,sp,rfl⟩ := fromOld ht
    obtain ⟨a,b,k⟩ := (cp hp).1.1 s sp
    exact ⟨j a,j b,image_kpair_l j full k⟩
  · intro x y y' e f
    obtain ⟨p,hp,a,b,⟨s,k,m⟩,rfl,rfl⟩ := origin e
    obtain ⟨q,hq,c,d,⟨t,l,n⟩,eq,rfl⟩ := origin f
    have ca := inj eq
    subst c
    obtain ⟨r,hr,rp,rq⟩ := gen.directed p q hp hq
    exact congrArg j ((cp hr).1.2 a b d ⟨s,k,((pos.2.2 r p).mp rp).2.2 s m⟩
      ⟨t,l,((pos.2.2 r q).mp rq).2.2 t n⟩)
  · intro x
    constructor
    · intro h
      obtain ⟨y,_,e⟩ := total x h
      exact ⟨y,e⟩
    · rintro ⟨y,xy⟩
      obtain ⟨p,hp,a,b,e,rfl,_⟩ := origin xy
      exact mem.mpr ((cp hp).2.1 a b e).1
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := (full Y y).mp hy
    obtain ⟨p,hp,a,e⟩ := outputs Z hw pos gen large hb
    exact ⟨j a,mem.mpr ((cp hp).2.1 a b e).1,liftPair hp e⟩

end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
