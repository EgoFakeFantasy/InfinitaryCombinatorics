import Formalizations.MeetingMADNegativeInner.NativeDyadicReciprocal

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf
include Z

variable (M : Structure.{u}) in
set_predicate SectionProductKey_d / sectionProductKey_m (Q V x z) in M :=
  ⟪∃ q ∈ Q, ∃ t, ∃ v ∈ V, kpair_sat_l(q,x,t) ∧ kpair_sat_l(z,q,v)⟫

/-- Literal tagging by x does not change one product-section size. -/
theoremₛ tagged_section_product_eq {Q T V A P x : M.Domain}
    (sec : ReciprocalSection_d M Q x T)
    (aLaw : ∀ z, M.mem z A ↔ SectionProductKey_d M Q V x z)
    (prod : M.IsCartesianProduct pairs P T V) :
    M.Equinumerous pairs A P := by
  obtainₛ f,fn,edge := ⟪z ∈ A ↦ y ∈ P |
    ∃ q t v, kpair_sat_l(z,q,v) ∧ kpair_sat_l(q,x,t) ∧ kpair_sat_l(y,t,v)⟫ using pairs
  case total =>
    intro z za
    obtain_dep ⟨q,qQ,t,v,vV,qt,zq⟩ := (aLaw z).mp za
    obtain_dep ⟨y,key⟩ := pairs.total t v
    exact ⟨y,q,t,v,zq,qt,key⟩
  case unique =>
    rintro z _ y y' ⟨q,t,v,zq,qt,key⟩ ⟨q',t',v',zq',qt',key'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M zq zq'
    have e := (kpair_injective_l M qt qt').2
    subst t'
    exact kpair_unique_l M Z.1 key key'
  case bound =>
    rintro z y za ⟨q,t,v,zq,qt,key⟩
    obtain_dep ⟨q',qQ,t',v',vV,qt',zq'⟩ := (aLaw z).mp za
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M zq zq'
    have e := (kpair_injective_l M qt qt').2
    subst t'
    exact (prod y).mpr ⟨t,(sec t).mpr ⟨q,qt,qQ⟩,v,vV,key⟩
  refine ⟨f,⟨fn,?_⟩,?_⟩
  · intro z z' y zy z'y
    obtain_dep ⟨_,q,t,v,zq,qt,key⟩ := (edge z y).mp zy
    obtain_dep ⟨_,q',t',v',zq',qt',key'⟩ := (edge z' y).mp z'y
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    have e := kpair_unique_l M Z.1 qt qt'
    subst q'
    exact kpair_unique_l M Z.1 zq zq'
  · intro y yp
    obtain_dep ⟨t,tT,v,vV,key⟩ := (prod y).mp yp
    obtain_dep ⟨q,qt,qQ⟩ := (sec t).mp tT
    obtain_dep ⟨z,zq⟩ := pairs.total q v
    have za := (aLaw z).mpr ⟨q,qQ,t,v,vV,qt,zq⟩
    exact ⟨z,za,(edge z y).mpr ⟨za,q,t,v,zq,qt,key⟩⟩

/-- The actual relation associating each index with all of its product
tokens is a set, even for arbitrary nonstandard finite indices. -/
theoremₛ section_product_key_relation {Y Q V W : M.Domain}
    (prod : M.IsCartesianProduct pairs W Q V) :
    ∃ H, ∀ x z, M.mem x Y →
      (Entry_d M x z H ↔ SectionProductKey_d M Q V x z) := by
  obtain_dep ⟨P,pProd⟩ := ZF.exists_cartesianProduct zf pairs Y W
  obtainₛ H,law := ⟪p ∈ P | ∃ x z, kpair_sat_l(p,x,z) ∧ sectionProductKey_sat_l(Q,V,x,z)⟫
  refine ⟨H,fun x z xy => ⟨?_,?_⟩⟩
  · rintro ⟨p,pair,hp⟩
    obtain_dep ⟨_,x',z',pair',key⟩ := (law p).mp hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact key
  · intro key
    obtain_dep ⟨q,qQ,t,v,vV,qt,zq⟩ := key
    have zw := (prod z).mpr ⟨q,qQ,v,vV,zq⟩
    obtain_dep ⟨p,pair⟩ := pairs.total x z
    exact ⟨p,pair,(law p).mpr ⟨(pProd p).mpr ⟨x,xy,z,zw,pair⟩,
      x,z,pair,q,qQ,t,v,vV,qt,zq⟩⟩

/-- Compare two literal products by comparing corresponding sections.
All local choices are assembled internally by the actual pieces theorem. -/
theoremₛ section_product_compare {Y Q R V D P H : M.Domain}
    (qP : M.IsCartesianProduct pairs P Q V)
    (rH : M.IsCartesianProduct pairs H R D)
    (keys : ∀ q, M.mem q Q → ∃ x, M.mem x Y ∧ ∃ t, KPair_d M q x t)
    (localSize : ∀ x, M.mem x Y → ∃ T T' A B,
      ReciprocalSection_d M Q x T ∧ ReciprocalSection_d M R x T' ∧
      M.IsCartesianProduct pairs A T V ∧ M.IsCartesianProduct pairs B T' D ∧
      M.CardinalLessOrEqual pairs A B) :
    M.CardinalLessOrEqual pairs P H := by
  obtain_dep ⟨L,lLaw⟩ := section_product_key_relation Z (Y:=Y) qP
  obtain_dep ⟨J,jLaw⟩ := section_product_key_relation Z (Y:=Y) rH
  apply CantorMass.pieces Z (I:=Y) (H:=L) (K:=J)
  · intro z zp
    obtain_dep ⟨q,qQ,v,vV,zq⟩ := (qP z).mp zp
    obtain_dep ⟨x,xy,t,qt⟩ := keys q qQ
    exact ⟨x,xy,(lLaw x z xy).mpr ⟨q,qQ,t,v,vV,qt,zq⟩⟩
  · intro x y z xy yy zh xz yz
    obtain_dep ⟨q,qR,t,d,dD,qt,zq⟩ := (jLaw x z xy).mp xz
    obtain_dep ⟨q',q'R,t',d',d'D,qt',zq'⟩ := (jLaw y z yy).mp yz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M zq zq'
    exact (kpair_injective_l M qt qt').1
  · intro x xy A' B' aLaw bLaw
    obtain_dep ⟨T,T',A,B,qSec,rSec,ap,bp,le⟩ := localSize x xy
    have eqA := tagged_section_product_eq Z qSec (fun z => (aLaw z).trans
      ⟨fun h => (lLaw x z xy).mp h.2,fun h => by
        obtain_dep ⟨q,qQ,t,v,vV,qt,zq⟩ := h
        exact ⟨(qP z).mpr ⟨q,qQ,v,vV,zq⟩,(lLaw x z xy).mpr ⟨q,qQ,t,v,vV,qt,zq⟩⟩⟩) ap
    have eqB := tagged_section_product_eq Z rSec (fun z => (bLaw z).trans
      ⟨fun h => (jLaw x z xy).mp h.2,fun h => by
        obtain_dep ⟨q,qR,t,d,dD,qt,zq⟩ := h
        exact ⟨(rH z).mpr ⟨q,qR,d,dD,zq⟩,(jLaw x z xy).mpr ⟨q,qR,t,d,dD,qt,zq⟩⟩⟩) bp
    obtain_dep ⟨f,fb⟩ := eqA
    obtain_dep ⟨g,gb⟩ := eqB.symm zf pairs
    exact CantorMass.trans Z ⟨f,fb.1⟩ (CantorMass.trans Z le ⟨g,gb.1⟩)

#print axioms tagged_section_product_eq
#print axioms section_product_compare
end Formalizations.MeetingMADNegativeInner
