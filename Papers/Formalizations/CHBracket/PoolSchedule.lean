import Formalizations.CHBracket.RelativeBound
import Formalizations.CHBracket.AlternatingRule
import StrictTower

/-!
# Repeating each ground family cofinally often at the first uncountable ordinal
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
namespace Pool
open Characteristics.Towers
variable {w D H V U L T W F G J E K O P N I₀ I₁ α β γ δ η ν ξ ζ
  f g h c d a b p q r s t u v x y z i j k l m n o : S.Domain}
local_alias "seq" => fun F i => S.IsSetFunction pairs F ∧ S.IsDomainOf pairs i F
local_alias "func" => S.IsSetFunctionFromTo pairs
local_alias "card" => S.CardinalLessOrEqual pairs
local_alias "Inf" => S.IsInfiniteCardinal pairs w X

set_predicate Slot_d / slot_m (F V i) in S :=
  ⟪∃ x u, kpair0_sat_l(x,V,u) ∧ rd_entry0_sat_l(x,i,F)⟫

include Z

theoremₛ slot_unique (h : S.IsSetInjectionFromTo pairs F P X) (r : Slot_d (S := S) F V i)
    (s : Slot_d (S := S) F W i) : V = W := by
  obtain ⟨x,u,k,t⟩ := r
  obtain ⟨y,v,l,a⟩ := s
  obtain rfl := h.2 _ _ _ t a
  exact (kpair_injective_l _ k l).1

theoremₛ first (hw : S.IsOmega w) (h : S.IsHartogsNumber pairs X w) :
    Inf ∧ S.IsLimitOrdinal X := by
  obtain ⟨f,b⟩ := ZF.exists_identityBijection zf pairs w
  have r := ZFC.hartogs_regular_l pairs Z hw ⟨ZF.omega_cardinal_l pairs zf hw,f,b.1⟩ h
  have m := (h.2 _ (hw.isOrdinal kp)).mpr ⟨f,b.1⟩
  exact ⟨⟨r.isCardinal,ZF.exists_inclusionInjection zf pairs
    (h.1.transitive.memberSubset m)⟩,r.isLimitOrdinal⟩

theoremₛ late_slot (hw : S.IsOmega w) (h : S.IsHartogsNumber pairs X w)
    (prod : S.IsCartesianProduct pairs P L X) (inj : S.IsSetInjectionFromTo pairs F P X)
    (l : S.mem V L) (m : S.mem i X) :
    ∃ j, S.mem j X ∧ S.mem i j ∧ Slot_d (S := S) F V j := by
  by_contra bad
  obtain ⟨r,t,v⟩ := (first Z hw h).2.2.2 _ m
  obtainₛ G, fn, spec := ⟪u ∈ X ↦ j ∈ r | ∃ x, kpair0_sat_l(x,V,u) ∧ rd_entry0_sat_l(x,j,F)⟫
    using pairs
  case total =>
    intro u a
    obtain ⟨x,b⟩ := (kp_pair_l kp).total V u
    obtain ⟨j,_,n⟩ := inj.1.2.2 x ((prod _).mpr ⟨V,l,u,a,b⟩)
    exact ⟨j,x,b,n⟩
  case bound =>
    rintro u j _ ⟨x,b,y⟩
    have c := inj.1.output_mem_of_pairMember y
    rcases h.1.compare_eq_l Z.1 c m with rfl | g | g
    · exact v
    · exact (h.1.mem t).transitive _ v _ g
    exact (bad ⟨j,c,g,x,u,b,y⟩).elim
  case unique =>
    rintro u _ j k ⟨x,a,b⟩ ⟨y,c,d⟩
    obtain rfl := (kp_pair_l kp).unique a c
    exact inj.1.1.2 _ _ _ b d
  have small : card X r := by
    refine ⟨G,fn,fun u v j a b => ?_⟩
    obtain ⟨_,x,p,e⟩ := (spec _ _).mp a
    obtain ⟨_,y,q,d⟩ := (spec _ _).mp b
    obtain rfl := inj.2 _ _ _ e d
    exact (kpair_injective_l _ p q).2
  exact KP.mem_irrefl_d kp X ((h.2 _ h.1).mpr (le_comp zf small
    ((h.2 _ (h.1.mem t)).mp t)))

theoremₛ schedule (hw : S.IsOmega w) (h : S.IsHartogsNumber pairs X w)
    (sz : card L X) (ne : ∃ V, S.mem V L) :
    ∃ G, func G X L ∧ ∀ V, S.mem V L → ∀ i, S.mem i X →
      ∃ j, S.mem j X ∧ S.mem i j ∧ Rd_entry_d j V G := by
  obtain ⟨P,prod⟩ := KP.kprod_exists_l kp L X
  obtain ⟨f,b⟩ := ZF.exists_identityBijection zf pairs X
  obtain ⟨F,inj⟩ := ZF.infinite_product_l pairs zf hw (first Z hw h).1 sz ⟨f,b.1⟩ prod
  obtain ⟨W,deflt⟩ := ne
  have det {i V U} (a : Slot_d (S := S) F V i) (b : Slot_d (S := S) F U i) :=
    slot_unique Z inj a b
  obtainₛ G, fn, spec := ⟪i ∈ X ↦ V ∈ L |
    slot_sat_l(F,V,i) ∨ ((¬ ∃ U, slot_sat_l(F,U,i)) ∧ V = W)⟫ using pairs
  case total =>
    intro i m
    by_cases a : ∃ U, Slot_d (S := S) F U i
    · exact ⟨_,.inl a.choose_spec⟩
    exact ⟨W,.inr ⟨a,rfl⟩⟩
  case bound =>
    rintro i V _ (⟨x,u,e,y⟩|⟨_,rfl⟩)
    · obtain ⟨U,l,t,_,r⟩ := (prod _).mp (inj.1.input_mem_of_pairMember y)
      exact (kpair_injective_l _ r e).1 ▸ l
    exact deflt
  case unique =>
    rintro i _ V U (r|⟨a,rfl⟩) (s|⟨b,rfl⟩)
    · exact det r s
    · exact (b ⟨_,r⟩).elim
    · exact (a ⟨_,s⟩).elim
    rfl
  refine ⟨G,fn,fun V l i m => ?_⟩
  obtain ⟨j,t,u,e⟩ := late_slot Z hw h prod inj l m
  exact ⟨j,t,u,(spec _ _).mpr ⟨t,.inl e⟩⟩

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
