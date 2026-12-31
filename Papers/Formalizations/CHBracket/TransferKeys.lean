import Formalizations.CHBracket.ColumnTrials
import Formalizations.CHBracket.IndexProduct

/-!
# Indices for a uniform transfer table

The palette and column table are fixed. A row is determined by
two ordinals and five pieces of finite pattern data. We use the
first model's internal pairing for the resulting seven entries.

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
open Palette
open TransitiveModel

namespace Transfer

set_predicate Key_d / key_m (z g r N E I D W) in S :=
  ⟪∃ a b u v t, kpair0_sat_l(z,u,v) ∧ kpair0_sat_l(u,a,b) ∧ kpair0_sat_l(a,g,r) ∧
    kpair0_sat_l(b,N,E) ∧ kpair0_sat_l(v,t,W) ∧ kpair0_sat_l(t,I,D)⟫

set_predicate Pass_d / pass_m (k B R L γ A X K z i) in S :=
  ⟪∃ g r N E I D W, Key_d(z,g,r,N,E,I,D,W) ∧
    ∀ u ∈ γ, ColumnTrial_d(B,R,X,g,i,r,u) → ∃ F, cert_sat_l(k,B,R,L,γ,A,K,N,E,I,D,W,i,u,F)⟫

variable {z g r N E I D W : S.Domain}

theorem pass_iff (k B R L γ A X K i : S.Domain) (m : Key_d (S := S) z g r N E I D W) :
    Pass_d (S := S) k B R L γ A X K z i ↔
      ∀ u, S.mem u γ → ColumnTrial_d (S := S) B R X g i r u →
        ∃ F, Cert_d (S := S) k B R L γ A K N E I D W i u F := by
  refine ⟨?_,fun h => ⟨_,_,_,_,_,_,_,m,h⟩⟩
  obtain ⟨a,b,u,v,t,p,q,l,n,e,h⟩ := m
  rintro ⟨g',r',N',E',I',D',W',⟨a',b',u',v',t',p',q',l',n',e',h'⟩,x⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S p p'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S q q'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S l l'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S n n'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S e e'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S h h'
  exact x

def Keys (κ : S.Domain) (P : S.Domain → Prop) :=
  Coupled (Coupled (Coupled (fun i => S.mem i κ) (fun i => S.mem i κ)) (Coupled P P))
    (Coupled (Coupled P P) P)

theorem listed_keys {M : TransitiveModel S} {P : S.Domain → Prop}
    (k : S.mem κ M.U) (a : Start_d S κ) (h : M.Listed κ P) :
    M.Listed κ (Keys κ P) := by
  have l := M.list_self k
  have v := h.product h k a
  exact ((l.product l k a).product v k a).product (v.product h k a) k a

theorem make_key (M : TransitiveModel S) {P : S.Domain → Prop}
    (g r N E I D W : M.X.Domain) (m : S.mem g.val κ) (s : S.mem r.val κ)
    (n : P N.val) (e : P E.val) (i : P I.val) (d : P D.val) (w : P W.val) :
    ∃ z : M.X.Domain, Keys κ P z.val ∧ Key_d (S := M.X) z g r N E I D W := by
  have q := (kp_pair_l (ZFCMinus.models_kp_l M.theory)).total
  obtain ⟨a,x⟩ := q g r
  obtain ⟨b,y⟩ := q N E
  obtain ⟨t,f⟩ := q I D
  obtain ⟨u,h⟩ := q a b
  obtain ⟨v,j⟩ := q t W
  obtain ⟨z,l⟩ := q u v
  exact ⟨z,⟨_,⟨_,⟨_,m,_,s,image_kpair_l M.val M.full x⟩,
    _,⟨_,n,_,e,image_kpair_l M.val M.full y⟩,image_kpair_l M.val M.full h⟩,
    _,⟨_,⟨_,i,_,d,image_kpair_l M.val M.full f⟩,_,w,image_kpair_l M.val M.full j⟩,
    image_kpair_l M.val M.full l⟩,a,b,u,v,t,l,h,x,y,j,f⟩

end Transfer

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
