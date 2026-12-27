import Formalizations.MeetingMADNegativeInner.DiamondGround

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open scoped YesMetaZFC.Tactic.Slim

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

universe u v
variable {M : Structure.{u}}

-- The predicate includes the complete *internal* ZFC certificate, not merely
-- external satisfaction of each standard axiom.
variable (I : kpair_convention_l.Interpretation M) in
set_predicate TransitiveZfc_d / transitiveZfc_m (X) in M using I satisfies transitiveZfc_read :=
  ⟪Formula.satisfies_isTransitive_iff(X) ∧ ∃ w c R,
    Formula.satisfies_isOmega_iff(w) ∧ smem_sat_l(c,X,R) ∧ zc_model_sat_l(w,c,X,R)⟫

/-- No internal transitive set carrying a full internal ZFC certificate. -/
def NoTransitiveZfc (M : Structure.{u}) (Z : M.Models ZF) : Prop :=
  ∀ X : M.Domain, ¬ TransitiveZfc_d (kp_pair_l (ZF.modelsKP Z)) X

theorem transitiveZfc_image {N : Structure.{v}} (ZM : M.Models ZF) (ZN : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {X : M.Domain} (hx : TransitiveZfc_d (kp_pair_l (ZF.modelsKP ZM)) X) :
    TransitiveZfc_d (kp_pair_l (ZF.modelsKP ZN)) (e X) := by
  obtain ⟨tr,w,c,R,hw,sm,cert⟩ := hx
  have hw' := image_omega_kp_l e inj full ZM (ZF.modelsKP ZN) hw
  exact ⟨image_transitive_l e full tr,e w,e c,e R,hw',
    image_smem_l e inj full (ZF.modelsKP ZM) (ZF.modelsKP ZN) sm,
    image_zc_model_l e inj full ZM ZN hw hw' cert⟩

/-- Actual inner minimum by internal separation and foundation. No external
well-foundedness of M is required. -/
theorem transitiveZfc_minimal (Z : M.Models ZF) {X : M.Domain}
    (hx : TransitiveZfc_d (kp_pair_l (ZF.modelsKP Z)) X) :
    ∃ Y, TransitiveZfc_d (kp_pair_l (ZF.modelsKP Z)) Y ∧
      ∀ x, M.mem x Y → ¬ TransitiveZfc_d (kp_pair_l (ZF.modelsKP Z)) x := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  let φ : UnarySchema 0 := {code := closedₛ transitiveZfc_m .newest}
  let η : Env M 0 := ⟨Fin.elim0,fun _ => X⟩
  have read (x : M.Domain) : φ.denote η x ↔ TransitiveZfc_d I x := by
    simp only [φ,schema_read]
    exact transitiveZfc_read I Z.1 (η.push x) .newest
  obtain ⟨A,spec⟩ := ZF.separation_exists_d Z φ η X
  by_cases h : ∃ a, M.mem a A
  · obtain ⟨Y,hy,min⟩ := KP.mem_minimal_exists_d K h
    have ⟨Yin,Ygood⟩ := (spec Y).mp hy
    refine ⟨Y,(read Y).mp Ygood,fun x hxy hg => min x ?_ hxy⟩
    exact (spec x).mpr ⟨hx.1 Y Yin x hxy,(read x).mpr hg⟩
  · exact ⟨X,hx,fun x hm hg => h ⟨x,(spec x).mpr ⟨hm,(read x).mpr hg⟩⟩⟩

/-- From an arbitrary ZFC model, possibly ill-founded and ω-nonstandard, get
an actual ZFC model with no internal transitive ZFC set model. If an initial
certificate exists take the internally membership-minimal such set. -/
theorem exists_noTransitiveZfc_from_model (C : M.Models ZFC) :
    ∃ (N : Structure.{u}) (D : N.Models ZFC), NoTransitiveZfc N (ZFC.models_zf_l D) := by
  let Z := ZFC.models_zf_l C
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  by_cases h : ∃ X, TransitiveZfc_d I X
  · obtain ⟨X,hx⟩ := h
    obtain ⟨Y,⟨tr,w,c,R,hw,sm,cert⟩,min⟩ := transitiveZfc_minimal Z hx
    let nx : Nonempty {x // M.mem x Y} := ⟨⟨cert.model.2.1.choose,cert.model.2.1.choose_spec⟩⟩
    let N := rt_model_l Y nx
    have D := cert.membership_l I Z hw sm nx
    let e : N.Domain → M.Domain := Subtype.val
    have inj : Function.Injective e := Subtype.val_injective
    have full : ∀ a y, M.mem y (e a) ↔ ∃ b, N.mem b a ∧ e b = y := by
      intro a y
      exact ⟨fun h => ⟨⟨y,tr a.val a.property y h⟩,h,rfl⟩,fun ⟨b,h,eq⟩ => eq ▸ h⟩
    exact ⟨N,D,fun a ha => min a.val a.property
      (transitiveZfc_image (ZFC.models_zf_l D) Z e inj full ha)⟩
  · exact ⟨M,C,fun X hx => h ⟨X,hx⟩⟩

/-- Pass to actual L, preserving absence of transitive coded ZFC sets. -/
theorem exists_l_noTransitiveZfc_from_model (C : M.Models ZFC) :
    ∃ (N : Structure.{u}) (D : N.Models ZFC),
      N.SatisfiesSentence Axioms.vl_axiom ∧ NoTransitiveZfc N (ZFC.models_zf_l D) := by
  obtain ⟨W,CW,no⟩ := exists_noTransitiveZfc_from_model C
  let Z := ZFC.models_zf_l CW
  let K := ZF.models_kpi_l Z
  let N := l_model_l K
  let D := l_model_zfc_l Z
  let e : N.Domain → W.Domain := Subtype.val
  have inj : Function.Injective e := Subtype.val_injective
  have full : ∀ a y, W.mem y (e a) ↔ ∃ b, N.mem b a ∧ e b = y := by
    intro a y
    exact ⟨fun h => ⟨⟨y,l_transitive_l K a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩
  exact ⟨N,D,l_model_vl_l K,fun a ha => no (e a)
    (transitiveZfc_image (ZFC.models_zf_l D) Z e inj full ha)⟩

#print axioms transitiveZfc_image
#print axioms transitiveZfc_minimal
#print axioms exists_noTransitiveZfc_from_model
#print axioms exists_l_noTransitiveZfc_from_model

end

end Formalizations.MeetingMADNegativeInner


