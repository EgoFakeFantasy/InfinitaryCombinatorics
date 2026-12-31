import Formalizations.CHBracket.AlternatingRule

/-!
# Four-place relations on ordinals

A decision is a pair of pairs ((x,y),(a,q)). The two inner pairs can
both be bounded by the doubleton in the outer pair. This makes lookup
a bounded formula without adding any coding parameters to the name.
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

namespace Palette
open Object
variable {κ d B R L F D V b p q r f x y a n i j : S.Domain}
local notation "under" => YesMetaZFC.Model.Forcing.Internal.Below_d S D V D

set_predicate Box_d / box_m (z x y a q) in S :=
  ⟪∃ s ∈ z, ∃ t ∈ s, ∃ u ∈ s, kpair0_sat_l(z,t,u) ∧ kpair0_sat_l(t,x,y) ∧ kpair0_sat_l(u,a,q)⟫

set_predicate Cell_d / cell_m (A x y a q) in S :=
  ⟪∃ z ∈ A, Box_d(z,x,y,a,q)⟫

variable {A z t u : S.Domain}

theorem box_delta {m} (z x y a q : Term m) : (box_m z x y a q).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (kpair0_delta_l ..))

theorem cell_delta {m} (A x y a q : Term m) : (cell_m A x y a q).IsDelta0 :=
  .existsMem _ (box_delta ..)

theorem box_of (e : KPair_d S z t u) (i : KPair_d S t x y)
    (j : KPair_d S u a q) : Box_d (S := S) z x y a q := by
  obtain ⟨r,s,b,f,g⟩ := e
  exact ⟨s,(g _).mpr (.inr rfl),t,(f _).mpr (.inl rfl),u,(f _).mpr (.inr rfl),
    ⟨r,s,b,f,g⟩,i,j⟩

theorem box_injective {b r} (e : Box_d (S := S) z x y a q)
    (f : Box_d (S := S) z i j b r) : x = i ∧ y = j ∧ a = b ∧ q = r := by
  obtain ⟨_,_,_,_,_,_,g,h,k⟩ := e
  obtain ⟨_,_,_,_,_,_,l,m,n⟩ := f
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S g l
  exact ⟨(kpair_injective_l S h m).1,(kpair_injective_l S h m).2,kpair_injective_l S k n⟩

include Z in
theoremₛ box_space (κ d B : S.Domain) :
    ∃ T, ∀ z, S.mem z T ↔ ∃ x, S.mem x κ ∧ ∃ y, S.mem y κ ∧
      ∃ a, S.mem a d ∧ ∃ q, S.mem q B ∧ Box_d (S := S) z x y a q := by
  obtain ⟨X,h⟩ := KP.kprod_exists_l kp κ κ
  obtain ⟨Y,k⟩ := KP.kprod_exists_l kp d B
  obtain ⟨T,t⟩ := KP.kprod_exists_l kp X Y
  refine ⟨T,fun z => ⟨?_,?_⟩⟩
  · intro l
    obtain ⟨r,i,s,j,p⟩ := (t z).mp l
    obtain ⟨x,u,y,v,e⟩ := (h r).mp i
    obtain ⟨a,w,q,b,f⟩ := (k s).mp j
    exact ⟨x,u,y,v,a,w,q,b,box_of p e f⟩
  rintro ⟨x,i,y,j,a,u,q,v,_,_,r,_,s,_,p,e,f⟩
  exact (t _).mpr ⟨r,(h _).mpr ⟨x,i,y,j,e⟩,s,(k _).mpr ⟨a,u,q,v,f⟩,p⟩

end Palette
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
