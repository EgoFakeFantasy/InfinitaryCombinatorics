import Formalizations.MeetingMADNegativeInner.ConstructibleAbsolute
import Formalizations.MeetingMADNegativeInner.NoTransitiveModel
import Formalizations.MeetingMADNegativeInner.StrongLimitDown

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.LargeCardinal

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {E : Structure.{w}}

/-- An actual inaccessible in any ZFC model yields a transitive set model
with the complete INTERNAL certificate. -/
theorem transitiveZfc_of_inaccessible (C : M.Models ZFC)
    {om κ : M.Domain} (hw : M.IsOmega om) (above : M.mem om κ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (sl : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) :
    ∃ X, TransitiveZfc_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨X,hX⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  obtain ⟨c,R,sm,cert⟩ := zc_inaccessible_l C hw above reg sl hX
  exact ⟨X,v_transitive_l I hX,om,c,R,hw,sm,cert⟩

/-- A measurable cardinal in a source model yields a complete coded transitive
ZFC set model inside its actual constructible model. -/
theorem l_transitiveZfc_of_measurable (C : N.Models ZFC)
    {κ : N.Domain} (hm : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) :
    ∃ X : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l C))).Domain,
      TransitiveZfc_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l
        (l_model_zfc_l (ZFC.models_zf_l C))))) X := by
  let Z := ZFC.models_zf_l C
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l (ZF.modelsKP Z)
  let L := l_model_l K
  let CL := l_model_zfc_l Z
  let ZL := ZFC.models_zf_l CL
  let J := kp_pair_l (ZF.modelsKP ZL)
  have r := hm.regular_l I Z
  have s := hm.strong_limit_l I C
  obtain ⟨_,om,_,hw,above,_,_,_⟩ := hm
  let e : L.Domain → N.Domain := Subtype.val
  have inj : Function.Injective e := Subtype.val_injective
  have full : ∀ a y, N.mem y (e a) ↔ ∃ b, L.mem b a ∧ e b = y := by
    intro a y
    exact ⟨fun h => ⟨⟨y,l_transitive_l K a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩
  let ν : L.Domain := ⟨κ,l_ordinal_l K r.isCardinal.1⟩
  obtain ⟨omL,hwL⟩ := ZF.exists_omega ZL
  have same : e omL = om := (image_omega_kp_l e inj full ZL (ZF.modelsKP Z) hwL).eq_l Z.1 hw
  have aboveL : L.mem omL ν := by
    change N.mem (e omL) κ
    rw [same]
    exact above
  have rl : L.IsRegularCardinal J ν := image_regular_down_l ZL Z e inj full r
  have sl : L.IsStrongLimitCardinal J ν := image_strong_limit_down CL C e inj full r s
  exact transitiveZfc_of_inaccessible CL hwL aboveL rl sl

/-- Two transitive full models with all ordinals in common via embeddings into
the same outer model have the same constructible image. If the first model
is V=L, the other's L embeds fully into it. -/
theorem l_into_constructible_ground (ZM : M.Models ZF) (ZN : N.Models ZF)
    (ZE : E.Models ZF) (vl : M.SatisfiesSentence Axioms.vl_axiom)
    (e : M.Domain → E.Domain) (j : N.Domain → E.Domain)
    (ei : Im_d (N := M) (M := E) e) (ji : Im_d (N := N) (M := E) j) :
    ∃ f : (l_model_l (ZF.models_kpi_l ZN)).Domain → M.Domain,
      Function.Injective f ∧ ∀ a y, M.mem y (f a) ↔
        ∃ b, (l_model_l (ZF.models_kpi_l ZN)).mem b a ∧ f b = y := by
  let L := l_model_l (ZF.models_kpi_l ZN)
  have pick (a : L.Domain) : ∃ x : M.Domain, e x = j a.val := by
    have l : L_d (j a.val) := (constructible_image_iff ZN ZE j ji _).mpr
      ⟨a.val,a.property,rfl⟩
    obtain ⟨x,_,eq⟩ := (constructible_image_iff ZM ZE e ei _).mp l
    exact ⟨x,eq⟩
  let f : L.Domain → M.Domain := fun a => (pick a).choose
  have comm (a : L.Domain) : e (f a) = j a.val := (pick a).choose_spec
  have inj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    apply ji.inj
    rw [← comm a,← comm b,eq]
  refine ⟨f,inj,fun a y => ?_⟩
  constructor
  · intro hy
    have hy' : E.mem (e y) (j a.val) := (comm a) ▸ ei.mem_l.mpr hy
    obtain ⟨b,hb,eq⟩ := (ji.full a.val (e y)).mp hy'
    let b' : L.Domain := ⟨b,l_transitive_l (ZF.models_kpi_l ZN) a.property hb⟩
    exact ⟨b',hb,ei.inj ((comm b').trans eq)⟩
  · rintro ⟨b,hb,rfl⟩
    apply ei.mem_l.mp
    rw [comm a,comm b]
    exact ji.mem_l.mpr hb

/-- If the constructible ground has no internal transitive ZFC set model, an
actual full same-ordinal outer world cannot have an inner measurable. This
requires neither externally well-founded models nor external proof codes. -/
theorem no_inner_measurable_of_constructible_ground
    (CM : M.Models ZFC) (CE : E.Models ZFC)
    (vl : M.SatisfiesSentence Axioms.vl_axiom)
    (no : NoTransitiveZfc M (ZFC.models_zf_l CM))
    (e : M.Domain → E.Domain) (ei : Im_d (N := M) (M := E) e) :
    ¬ Im_measurable_d (ZFC.models_zf_l CE) := by
  rintro ⟨N,j,CN,jclass,κ,hm⟩
  obtain ⟨X,hX⟩ := l_transitiveZfc_of_measurable CN hm
  obtain ⟨f,fi,ff⟩ := l_into_constructible_ground (ZFC.models_zf_l CM)
    (ZFC.models_zf_l CN) (ZFC.models_zf_l CE) vl e j ei jclass.inner_l
  exact no (f X) (transitiveZfc_image
    (ZFC.models_zf_l (l_model_zfc_l (ZFC.models_zf_l CN)))
    (ZFC.models_zf_l CM) f fi ff hX)

/-- Genuine forcing preservation for the arbitrary-model ground construction. -/
theorem l_ground_forcing_no_inner_measurable {M : Structure.{u}}
    (C : M.Models ZFC) (vl : M.SatisfiesSentence Axioms.vl_axiom)
    (no : NoTransitiveZfc M (ZFC.models_zf_l C))
    {B R z : M.Domain} {G : M.Domain → Prop}
    (O : Cond_order_d M B R z)
    (hg : Generic_d M B R z G) :
    ¬ Im_measurable_d (ZFC.models_zf_l (preserves_zfc_l O C hg)) := by
  obtain ⟨b,hb⟩ := hg.inhabited
  obtain ⟨e,_,ef,ei,eo⟩ := check_map_ordinals_l O (ZFC.models_zf_l C) hg hb
  exact no_inner_measurable_of_constructible_ground C (preserves_zfc_l O C hg) vl no e
    ⟨ei,ef,fun a ha => by
      obtain ⟨b,_,eq⟩ := (eo a).mp ha
      exact ⟨b,eq⟩⟩

#print axioms transitiveZfc_of_inaccessible
#print axioms l_transitiveZfc_of_measurable
#print axioms l_into_constructible_ground
#print axioms no_inner_measurable_of_constructible_ground
#print axioms l_ground_forcing_no_inner_measurable

end

end Formalizations.MeetingMADNegativeInner
