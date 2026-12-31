import Formalizations.CHBracket.RowCover
import Formalizations.CHBracket.AlternatingCardinal
import Formalizations.CHBracket.RowChain

/-!
# Preservation of the length and identification of ω₂

A purported bijection from below κ or a short cofinal sequence in
the quotient has bounded range. This uses the variable-size chain
condition, so no uniform small bound for all antichains is needed.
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

variable (lt : Inaccessible_d (pairing P.z) κ) (h : P.Row κ D V)
    (gen : Generic_d S D V D U)
    {e : S.Domain → (P.ext D V U).Domain} (m : P.Ground D V U e)
include lt h gen m

theorem regular_of_chain (chain : Chain_d I κ D V) :
    (late).IsRegularCardinal (pairing m.zfc) (e κ) := by
  have z := ZFC.models_zf_l m.zfc
  have k := ZF.modelsKP z
  have o := image_ordinal_l e m.inj m.full P.z.1
    (internal_foundation_l (P.stable h).1.order (ZFC.models_zf_l P.z) gen) P.ordinal
  have mem {a b} := image_member_l e m.inj m.full (a := a) (b := b)
  have lim : (late).IsLimitOrdinal (e κ) := by
    refine ⟨o,⟨e P.ω,mem.mpr (P.omega_lt lt)⟩,fun a ha => ?_⟩
    obtain ⟨i,t,rfl⟩ := (m.full κ a).mp ha
    obtain ⟨b,bk,ib⟩ := lt.2.1.isLimitOrdinal.2.2 i t
    exact ⟨e b,mem.mpr bk,mem.mpr ib⟩
  refine ⟨⟨o,?_⟩,lim.hasCofinalOrdinalSequence_self z _,?_⟩
  · rintro a ha ⟨F,f⟩
    obtain ⟨i,t,rfl⟩ := (m.full κ a).mp ha
    obtain ⟨β,l,u⟩ := P.bounded lt h chain gen m t f.1.1
    obtain ⟨x,_,xy⟩ := f.2 (e β) (mem.mpr l)
    exact KP.mem_irrefl_d k (e β) (u x _ xy)
  · rintro a ⟨F,f⟩
    rcases KP.ordinal_trichotomy_l k o f.isIncreasing.1.1.1 with eq|q|q
    · exact .inl eq
    · exact .inr q
    obtain ⟨i,t,rfl⟩ := (m.full κ a).mp q
    obtain ⟨β,b,u⟩ := P.bounded lt h chain gen m t f.isSetFunctionFromTo
    obtain ⟨Y,r,un⟩ := f.isLimit.2.2
    obtain ⟨v,vy,yv⟩ := (un (e β)).mp (mem.mpr b)
    obtain ⟨x,xv⟩ := (r v).mp vy
    have self := (o.mem (mem.mpr b)).transitive v (u x v xv) _ yv
    exact (KP.mem_irrefl_d k (e β) self).elim

theorem omega_two (count : CountableModels.SetForcing.Enumerated S) :
    (late).IsRegularCardinal (pairing m.zfc) (e κ) ∧
      (late).IsHartogsNumber (pairing m.zfc) (e κ) (e P.X) := by
  have chain : Chain_d I κ D V := fun _ => P.chain count lt h
  have r := P.regular_of_chain lt h gen m chain
  exact ⟨r,P.second lt.2.1.isLimitOrdinal h gen m (P.first_lt lt) r.1⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
