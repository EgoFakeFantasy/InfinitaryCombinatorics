import Formalizations.CHBracket.RelativePowerSet
import Formalizations.CHBracket.RelativeRegular

/-!
# The strongly Ramsey assertion implies inaccessibility in ZFC

Haoxuan Ye

The implication is a derivation in the pure first-order Project calculus.
No assumption about the height or natural numbers of the ground is used.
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

section
variable (z : S.Models ZFC)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
include z

theorem comparable {X} (h : Start_d S κ) (no : ¬ S.CardinalLessOrEqual J κ X) :
    S.CardinalLess J X κ := by
  have Z := ZFC.models_zf_l z
  have k := ZF.modelsKP Z
  have c := cardinal k h
  obtain ⟨d,f,od,a,b⟩ := ZFC.ordinal_enum_l z J X
  obtain ⟨_,identity⟩ := ZF.exists_identityBijection Z J d
  have m := ZF.ordinal_image_bound_l J Z od ⟨_,identity.1⟩ a b
  obtain ⟨u,t⟩ := ZF.exists_hartogsNumber Z J d
  obtain ⟨v,g,_,cv,r⟩ := ZF.small_enumeration_l J Z (t.isCardinal Z J)
    ((t.2 d od).mpr ⟨_,identity.1⟩) m
  have lt : S.mem v κ := by
    rcases KP.ordinal_trichotomy_l k cv.1 c.1 with rfl|l|l
    · exact False.elim (no ⟨_,r.1⟩)
    · exact l
    · exact False.elim (no (le_comp Z (ZF.exists_inclusionInjection Z J (cv.1.transitive _ l))
        ⟨_,r.1⟩))
  obtain ⟨_,s⟩ := Structure.Equinumerous.symm Z J ⟨g,r⟩
  refine ⟨le_comp Z ⟨_,s.1⟩ (ZF.exists_inclusionInjection Z J (c.1.transitive _ lt)),?_⟩
  intro eq
  obtain ⟨_,q⟩ := eq.symm Z J
  exact no ⟨_,q.1⟩

theorem strong_limit (h : StrongAt_d S κ) : S.IsStrongLimitCardinal J κ :=
  ⟨cardinal _ h.1,fun _ m _ p => comparable z h.1 (no_injection z h m p)⟩

theorem regular (h : StrongAt_d S κ) : S.IsRegularCardinal J κ := by
  obtain ⟨W,_⟩ := choose_source z h (show S.MemberSubset κ κ from fun _ t => t)
  exact W.regular

end

section
variable (I : kpair_convention_l.Interpretation S)

set_predicate Inaccessible_d / inaccessible_m (k) in S using I :=
  ⟪(∃ w, Formula.satisfies_isOmega_iff(w) ∧ w ∈ k) ∧
    Formula.satisfies_isRegularCardinal_iff(k) ∧ Formula.satisfies_isStrongLimitCardinal_iff(k)⟫

set_predicate InaccessibleConsequence_d / inaccessibleConsequence_m () bound in S using I :=
  ⟪∀ k, strongAt_sat_l(k) → inaccessible_sat_l(k)⟫

end

def inaccessibleConsequence : Sentence :=
  ⟨inaccessibleConsequence_m,inaccessibleConsequence_m_freeClosed⟩

theorem inaccessible (z : S.Models ZFC) (h : StrongAt_d S κ) :
    Inaccessible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) κ := by
  obtain ⟨_,hw⟩ := ZF.exists_omega (ZFC.models_zf_l z)
  exact ⟨⟨_,hw,uncountable (ZFC.models_zf_l z) h.1 hw⟩,regular z h,strong_limit z h⟩

theorem derive_inaccessible : Derives ZFC inaccessibleConsequence := by
  apply Object.LargeModels.complete (.zf .extensionality)
  intro M z
  let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
  rw [Object.at_env _ M.nonempty.some]
  exact (inaccessibleConsequence_sat_l I z.1 _).mpr (fun _ h => inaccessible z h)

end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
