import Formalizations.CHBracket.AlternatingUnion
import Formalizations.CHBracket.AlternatingCollapse

/-!
# All intermediate ordinals are small in the final extension

No chain condition is used to produce the surjections. Once the
length remains a cardinal, the check map identifies the two successor
cardinals. The continuum criterion separates the two remaining bounds.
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

namespace Run
variable {κ : S.Domain} (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

variable {γ α β B R C T D V : S.Domain} {U : S.Domain → Prop}
local notation "cut" => (fun p => S.mem p B ∧ U p)
local notation "early" => P.ext B R (fun p => S.mem p B ∧ U p)
local notation "late" => P.ext D V U

variable (lim : S.IsLimitOrdinal κ) (fin : P.Row κ D V) (gen : Generic_d S D V D U)
    {e : S.Domain → (P.ext D V U).Domain} (m : P.Ground D V U e)
include lim fin gen m

theorem surject (i : S.mem γ κ) :
    ∃ Y F, S.SuccessorOf Y γ ∧
      (late).IsSetFunctionFromTo (pairing m.zfc) F (e P.X) (e Y) ∧
      (late).IsSetSurjectiveOnto (pairing m.zfc) F (e P.X) (e Y) := by
  obtain ⟨_,a,d,Y,_,_,B,R,C,T,dk,_,_,_,s,y,_,h,l,_,t⟩ := P.block lim i
  have ak := lim.1.transitive.memberSubset dk a s.predecessor_mem
  obtain ⟨j,pre⟩ := prefix_model P.z (P.stable h).1.order (P.stable fin).1.order
    (P.linked h fin (lim.1.transitive.memberSubset ak)) gen
  obtain ⟨f,g⟩ := P.ground h pre.generic
  obtain ⟨Q,J,H,pos,sub,u⟩ :=
    P.collapse_generic h l fin s (lim.1.transitive.memberSubset dk) t gen pre g
  have ny := (image_member_l f g.inj g.full).mpr y.predecessor_mem
  obtain ⟨F,fn,onto⟩ := collapse_union pre.zfc m.zfc g.nat pos
    (g.first.not_cardinalLessOrEqual (ZF.modelsKP (ZFC.models_zf_l g.zfc)))
    ⟨f γ,ny⟩ j pre.injective pre.full sub u
  rw [P.commute h pre m g P.X,P.commute h pre m g Y] at fn onto
  exact ⟨Y,F,y,fn,onto⟩

theorem small {a} (h : a ∈ e κ) : (late).CardinalLessOrEqual (pairing m.zfc) a (e P.X) := by
  obtain ⟨i,t,rfl⟩ := (m.full κ a).mp h
  obtain ⟨Y,F,y,fn,sur⟩ := P.surject lim fin gen m t
  have sub : (late).MemberSubset (e i) (e Y) := by
    intro r hr
    obtain ⟨x,u,rfl⟩ := (m.full i r).mp hr
    exact (image_member_l e m.inj m.full).mpr ((y x).mpr (.inl u))
  have z := ZFC.models_zf_l m.zfc
  obtain ⟨_,ha⟩ := ZF.exists_inclusionInjection z (pairing m.zfc) sub
  obtain ⟨_,hb⟩ := ZFC.surjection_bound_l (pairing m.zfc) m.zfc fn sur
  exact ZF.exists_compositionInjection z (pairing m.zfc) ha hb

theorem second (long : S.mem P.X κ) (card : (late).IsCardinal (pairing m.zfc) (e κ)) :
    (late).IsHartogsNumber (pairing m.zfc) (e κ) (e P.X) := by
  have z := ZFC.models_zf_l m.zfc
  have no := ZF.cardinal_not_le_member_l (pairing m.zfc) z card
    ((image_member_l e m.inj m.full).mpr long)
  refine ⟨card.1,fun a oa => ⟨P.small lim fin gen m,?_⟩⟩
  intro h
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oa card.1 with rfl|t|t
  · exact (no h).elim
  · exact t
  · obtain ⟨_,u⟩ := ZF.exists_inclusionInjection z (pairing m.zfc) (oa.transitive.memberSubset t)
    obtain ⟨_,v⟩ := h
    exact (no (ZF.exists_compositionInjection z (pairing m.zfc) u v)).elim

omit lim in
theorem continuum {cf Q} (c : S.IsCofinality I cf κ) (large : S.mem P.ω cf)
    (card : (late).IsCardinal (pairing m.zfc) (e κ))
    (reg : (late).IsCofinality (pairing m.zfc) (e κ) (e κ))
    (power : (late).IsPowerSetOf Q (e P.ω))
    (upper : (late).CardinalLessOrEqual (pairing m.zfc) Q (e κ)) :
    (late).IsCardinalOf (pairing m.zfc) (e κ) Q :=
  continuum_of_missing m.zfc m.nat power card (fun _ _ => P.lower c large fin gen m reg) upper

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
