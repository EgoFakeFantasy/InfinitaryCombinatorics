import Formalizations.MeetingMADNegativeInner.RelativeConsistencySource

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen
open YesMetaZFC.Model.Forcing.Internal

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

/-- A fixed pure object-language sufficient assertion for the library's
no-inner-measurable predicate: L has no transitive set carrying the
complete, internally quantified ZFC certificate. -/
def noTransitiveZfcInLSentence : Sentence :=
  ⟨l_rel_m noTransitiveZfcSentence.formula,
    l_rel_closed_l _ noTransitiveZfcSentence.freeClosed⟩

theorem noTransitiveZfcInL_sentence_iff (Z : M.Models ZF) :
    M.SatisfiesSentence noTransitiveZfcInLSentence ↔
      NoTransitiveZfc (l_model_l (ZF.models_kpi_l Z))
        (ZFC.models_zf_l (l_model_zfc_l Z)) := by
  let K := ZF.models_kpi_l Z
  let L := l_model_l K
  have rel : M.SatisfiesSentence noTransitiveZfcInLSentence ↔
      L.SatisfiesSentence noTransitiveZfcSentence := by
    rw [Structure.satisfiesSentence_iff,Structure.satisfiesSentence_iff]
    constructor
    · intro h f
      apply (l_rel_sat_l K noTransitiveZfcSentence.formula ⟨Fin.elim0,f⟩).mpr
      exact (Formula.closed_env_l (l_rel_m noTransitiveZfcSentence.formula)
        (l_rel_closed_l _ noTransitiveZfcSentence.freeClosed)
        (funext fun i => Fin.elim0 i)).mp (h (fun x => (f x).val))
    · intro h g
      let f := fun _ : FreeVarId => Classical.choice L.nonempty
      have t := (l_rel_sat_l K noTransitiveZfcSentence.formula ⟨Fin.elim0,f⟩).mp (h f)
      exact (Formula.closed_env_l (l_rel_m noTransitiveZfcSentence.formula)
        (l_rel_closed_l _ noTransitiveZfcSentence.freeClosed)
        (funext fun i => Fin.elim0 i)).mp t
  exact rel.trans (noTransitiveZfc_sentence_iff _)

/-- First-order statement implies the exact actual inner-model predicate,
for arbitrary (also ill-founded and ω-nonstandard) ZFC models. -/
theorem noInnerMeasurable_of_object_sentence (C : M.Models ZFC)
    (h : M.SatisfiesSentence noTransitiveZfcInLSentence) :
    ¬ Im_measurable_d (ZFC.models_zf_l C) := by
  let Z := ZFC.models_zf_l C
  let K := ZF.models_kpi_l Z
  let L := l_model_l K
  let CL := l_model_zfc_l Z
  let e : L.Domain → M.Domain := Subtype.val
  have im : Im_d (N := L) (M := M) e := by
    refine ⟨Subtype.val_injective,?_,?_⟩
    · intro a y
      exact ⟨fun h => ⟨⟨y,l_transitive_l K a.property h⟩,h,rfl⟩,
        fun ⟨x,h,eq⟩ => eq ▸ h⟩
    · intro a ha
      exact ⟨⟨a,l_ordinal_l K ha⟩,rfl⟩
  exact no_inner_measurable_of_constructible_ground CL C (l_model_vl_l K)
    (noTransitiveZfcInL_sentence_iff Z |>.mp h) e im

/-- The stronger first-order assertion, not only the external
Im_measurable_d predicate, is preserved in all same-ordinal full
outer models of the chosen no-code constructible ground. -/
theorem object_sentence_of_outer_constructible_ground
    (C : M.Models ZFC) (CE : E.Models ZFC)
    (vl : M.SatisfiesSentence Axioms.vl_axiom)
    (no : NoTransitiveZfc M (ZFC.models_zf_l C))
    (e : M.Domain → E.Domain) (im : Im_d (N := M) (M := E) e) :
    E.SatisfiesSentence noTransitiveZfcInLSentence := by
  let ZE := ZFC.models_zf_l CE
  have idim : Im_d (N := E) (M := E) id :=
    ⟨fun _ _ h => h,fun a y => ⟨fun h => ⟨y,h,rfl⟩,fun ⟨x,h,eq⟩ => eq ▸ h⟩,
      fun a _ => ⟨a,rfl⟩⟩
  obtain ⟨f,fi,ff⟩ := l_into_constructible_ground (ZFC.models_zf_l C)
    ZE ZE vl e id im idim
  apply (noTransitiveZfcInL_sentence_iff ZE).mpr
  intro X hX
  exact no (f X) (transitiveZfc_image (ZFC.models_zf_l (l_model_zfc_l ZE))
    (ZFC.models_zf_l C) f fi ff hX)

/-- Actual set-generic extension satisfies the literal sufficient object
sentence. Consequently a later actual forced negative statement can be
combined with it by ordinary Project soundness / consistency. -/
theorem object_sentence_after_set_forcing {M : Structure.{u}}
    (C : M.Models ZFC) (vl : M.SatisfiesSentence Axioms.vl_axiom)
    (no : NoTransitiveZfc M (ZFC.models_zf_l C))
    {B R z : M.Domain} {G : M.Domain → Prop}
    (O : Cond_order_d M B R z) (hG : Generic_d M B R z G) :
    (extension_l M (ZFC.models_zf_l C) B R z G).SatisfiesSentence
      noTransitiveZfcInLSentence := by
  obtain ⟨b,hb⟩ := hG.inhabited
  obtain ⟨e,_,ef,ei,eo⟩ := check_map_ordinals_l O (ZFC.models_zf_l C) hG hb
  exact object_sentence_of_outer_constructible_ground C (preserves_zfc_l O C hG) vl no e
    ⟨ei,ef,fun a ha => by obtain ⟨b,_,eq⟩ := (eo a).mp ha; exact ⟨b,eq⟩⟩

/-- Exact syntactic closing receiver. A genuine ZFC model satisfying the two
literal sentences gives consistency of their joint extension. This is not
an assumption of either sentence; the preceding and actual factor theorems
are the intended sources. -/
theorem joint_consistency_of_model {M : Structure.{u}} (C : M.Models ZFC)
    (negative : Sentence) (hn : M.SatisfiesSentence negative)
    (hl : M.SatisfiesSentence noTransitiveZfcInLSentence) :
    Consistent (fun s => ZFC s ∨ s = negative ∨ s = noTransitiveZfcInLSentence) := by
  apply consistent_l (M := M)
  refine ⟨C.1,fun s hs => ?_⟩
  rcases hs with hz | rfl | rfl
  · exact C.2 s hz
  · exact hn
  · exact hl

/-- One and the same countable initial ground, from exact syntactic
Con(ZFC), has the actual CH/diamond source and supplies both the literal
stronger object sentence and the exact no-measurable property in all set
generic extensions. -/
theorem exists_countable_l_diamond_ground_with_object_preservation
    (hcon : Consistent ZFC) :
    ∃ (M : Structure.{0}) (C : M.Models ZFC),
      (∃ e : Nat → M.Domain, Function.Surjective e) ∧
      M.SatisfiesSentence Axioms.vl_axiom ∧
      NoTransitiveZfc M (ZFC.models_zf_l C) ∧
      GCH_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ∧
      (let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
       ∃ om w1 w2 S,
        M.IsOmega om ∧ M.IsHartogsNumber I w1 om ∧ M.IsHartogsNumber I w2 w1 ∧
        M.IsRegularCardinal I w1 ∧ M.IsRegularCardinal I w2 ∧
        Oc_stationary_d w2 S ∧
        (∀ i, M.mem i S ↔ M.mem i w2 ∧ M.IsCofinality I w1 i) ∧
        Diamond.Exists_d w2 S) ∧
      ∀ {B R z : M.Domain} {G : M.Domain → Prop}
        (O : Cond_order_d M B R z) (hG : Generic_d M B R z G),
        (extension_l M (ZFC.models_zf_l C) B R z G).SatisfiesSentence
          noTransitiveZfcInLSentence ∧
        ¬ Im_measurable_d (ZFC.models_zf_l (preserves_zfc_l O C hG)) := by
  obtain ⟨M,C,vl,no,e,he⟩ := countable_l_noTransitiveZfc_of_consistency hcon
  exact ⟨M,C,⟨e,he⟩,vl,no,js_gch_l (ZFC.models_zf_l C) vl,
    internal_diamond_omega2 C vl,fun O hG =>
      ⟨object_sentence_after_set_forcing C vl no O hG,
        l_ground_forcing_no_inner_measurable C vl no O hG⟩⟩

#print axioms exists_countable_l_diamond_ground_with_object_preservation
#print axioms noTransitiveZfcInL_sentence_iff
#print axioms noInnerMeasurable_of_object_sentence
#print axioms object_sentence_after_set_forcing
#print axioms joint_consistency_of_model

end

end Formalizations.MeetingMADNegativeInner

