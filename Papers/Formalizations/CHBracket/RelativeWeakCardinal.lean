import Formalizations.CHBracket.RelativeThin
import Formalizations.CHBracket.RelativeTowerSentence

/-!
# Inaccessibility from the weaker parameter hypothesis

To exclude a short cofinal map, choose a source containing that
particular graph. To exclude an injection into a smaller power set
use the incidence relation. Only subset parameters are needed.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

def LocalMeasures (S : Structure.{1}) (κ : S.Domain) : Prop :=
  Start_d S κ ∧ ∀ A, S.MemberSubset A κ → ∃ W : Frame (S := S) κ, S.mem A W.U

namespace LocalMeasures

variable (z : S.Models ZFC) (h : LocalMeasures S κ)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
include z h

theorem grid {R} (r : GridSubset (S := S) κ R) : ∃ W : Frame (S := S) κ, S.mem R W.U := by
  obtain ⟨A,b,t⟩ := grid_code (ZFC.models_zf_l z) h.1 R
  obtain ⟨W,m⟩ := h.2 A b
  exact ⟨W,W.decode r m t⟩

theorem regular : S.IsRegularCardinal J κ := by
  have Z := ZFC.models_zf_l z
  have K := ZF.modelsKP Z
  have o := cardinal K h.1
  have l := limit Z h.1
  refine ⟨o,l.hasCofinalOrdinalSequence_self Z _,?_⟩
  rintro a ⟨f,t⟩
  rcases KP.ordinal_trichotomy_l K o.1 t.isIncreasing.1.1.1 with e|e|e
  · exact .inl e
  · exact .inr e
  have q := fn0_of_function_l K t.isSetFunctionFromTo
  have b : GridSubset (S := S) κ f := by
    intro p u
    obtain ⟨i,m,j,n,r⟩ := q.1 _ u
    exact ⟨_,o.1.transitive _ e _ m,_,n,r⟩
  obtain ⟨W,m⟩ := h.grid z b
  obtain ⟨C,c,u⟩ := W.bounds_graph e m q
  obtain ⟨x,p⟩ := W.positive c
  obtain ⟨r,g,d⟩ := t.isLimit.2.2
  obtain ⟨y,b',j⟩ := (d _).mp ((W.internal _ c).2 _ p)
  obtain ⟨i,a'⟩ := (g _).mp b'
  exact False.elim (u _ p _ _ a' j)

theorem strong_limit : S.IsStrongLimitCardinal J κ := by
  refine ⟨cardinal _ h.1,fun a m _ p => comparable z h.1 (no_injection_of_block z p m ?_)⟩
  intro R r
  obtain ⟨W,u⟩ := h.grid z r
  exact ⟨W,W.thin u m⟩

theorem inaccessible : Inaccessible_d J κ := by
  obtain ⟨w,a⟩ := ZF.exists_omega (ZFC.models_zf_l z)
  exact ⟨⟨_,a,uncountable (ZFC.models_zf_l z) h.1 a⟩,h.regular z,h.strong_limit z⟩

end LocalMeasures

theorem local_of_supply (z : S.Models ZFC)
    (h : CountableSupply_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) κ) :
    LocalMeasures S κ := by
  obtain ⟨s,_,_,_,_,t⟩ := h
  refine ⟨s,fun A m => ?_⟩
  obtain ⟨_,_,b,_,a,d⟩ := t A (subset_light z s m)
  exact ⟨loadFrame z s b d,a⟩

end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
