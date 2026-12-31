import Formalizations.CHBracket.ColorReading
import Formalizations.CHBracket.ColorBoxes

/-!
# Encoding open tests in a model with pairing and separation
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
namespace Reflection
open Palette
variable {B R L X Y F A i r g p s x q u v : S.Domain} {G : S.Domain → Prop}
variable {D N K H T t d k j a : S.Domain}

def Space (X B T : S.Domain) :=
  ∀ z, S.mem z T ↔ ∃ i, S.mem i X ∧ ∃ r, S.mem r X ∧
    ∃ k, S.mem k X ∧ ∃ p, S.mem p B ∧ Box_d (S := S) z i r k p

theorem space (K : S.Models KP) (X B : S.Domain) :
    ∃ T, Space (S := S) X B T := by
  obtain ⟨D,h⟩ := KP.kprod_exists_l K X X
  obtain ⟨Y,k⟩ := KP.kprod_exists_l K X B
  obtain ⟨T,t⟩ := KP.kprod_exists_l K D Y
  refine ⟨T,fun z => ⟨?_,?_⟩⟩
  · intro l
    obtain ⟨r,i,s,j,p⟩ := (t z).mp l
    obtain ⟨x,u,y,v,e⟩ := (h r).mp i
    obtain ⟨a,w,q,b,f⟩ := (k s).mp j
    exact ⟨x,u,y,v,a,w,q,b,box_of p e f⟩
  rintro ⟨x,i,y,j,a,u,q,v,_,_,r,_,s,_,p,e,f⟩
  exact (t _).mpr ⟨r,(h _).mpr ⟨x,i,y,j,e⟩,s,(k _).mpr ⟨a,u,q,v,f⟩,p⟩

theorem box (K : S.Models KP) (i r k p : S.Domain) :
    ∃ z, Box_d (S := S) z i r k p := by
  obtain ⟨x,e⟩ := (kp_pair_l K).total i r
  obtain ⟨y,h⟩ := (kp_pair_l K).total k p
  obtain ⟨z,t⟩ := (kp_pair_l K).total x y
  exact ⟨z,box_of t e h⟩

theorem encoded (K : S.Models KP) (s : Space (S := S) X B T)
    {P : S.Domain → S.Domain → S.Domain → Prop}
    (e : ∀ z, S.mem z D ↔ S.mem z T ∧ ∃ i r p, Box_d (S := S) z i r r p ∧ P i r p)
    (m : S.mem i X) (u : S.mem r X) (h : S.mem p B) :
    Cell_d (S := S) D i r r p ↔ P i r p := by
  constructor
  · rintro ⟨z,l,k⟩
    obtain ⟨_,_,_,_,t,a⟩ := (e z).mp l
    obtain ⟨rfl,rfl,_,rfl⟩ := box_injective k t
    exact a
  intro v
  obtain ⟨z,l⟩ := box K i r r p
  exact ⟨z,(e _).mpr ⟨(s z).mpr ⟨i,m,r,u,r,u,p,h,l⟩,i,r,p,l,v⟩,l⟩

end Reflection
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
