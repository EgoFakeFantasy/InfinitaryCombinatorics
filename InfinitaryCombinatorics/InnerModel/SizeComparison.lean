import InfinitaryCombinatorics.InnerModel.CoreBounds
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # Size comparison below a correct Hartogs number

Correctness on ordinal arguments gives the same bound for every set in
the inner model by taking its cardinal there. This works even when the
inner model's representative of the set has collapsed outside it.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u v
section
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
  (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
variable {a t B : M.Domain}
include Z W inj full

theoremₛ width_image (size : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B a) :
    N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP W)) (e B) (e a) := by
  obtain_dep ⟨f,b⟩ := size
  exact ⟨e f,KP.kp_injection_image_l k l e inj full b⟩

/-- One cannot in general pull back an injection. Bound the image of a
source cardinal representing the set, then use the Hartogs tests. -/
theoremₛ width_iff (cm : M.Models ZFC) (ht : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP Z)) t a)
    (hu : N.IsHartogsNumber (kp_pair_l (ZF.modelsKP W)) (e t) (e a)) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B a ↔ N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP W)) (e B) (e a) := by
  refine ⟨width_image Z W e inj full,?_⟩
  rintro ⟨g,small⟩
  obtain_dep ⟨q,cq,bj⟩ := ZFC.cardinal_rep_l (kp_pair_l (ZF.modelsKP Z)) cm B
  obtain_dep ⟨f,b⟩ := bj
  have hq := (KP.kp_ord_image_l k l e inj full).mp cq.1
  have mq := (hu.2 _ hq).mpr (ZF.exists_compositionInjection W (kp_pair_l (ZF.modelsKP W))
    (KP.kp_injection_image_l k l e inj full b.1) small)
  obtain_dep ⟨_,qa⟩ := (ht.2 q cq.1).mp ((KP.kp_mem_image_l e inj full).mp mq)
  have eq : M.Equinumerous (kp_pair_l (ZF.modelsKP Z)) q B := ⟨f,b⟩
  obtain_dep ⟨_,inv⟩ := eq.symm Z (kp_pair_l (ZF.modelsKP Z))
  exact ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inv.1 qa

end

variable {M : Structure.{u}}

section
variable (p : M.Models KP)

set_predicate CoreSizeAgreement / coreSizeAgreement_m (w a) in M using (kp_pair_l p), p :=
  ⟪∀ X, Dj_core_d(w,X) →
    (Formula.satisfies_cardinalLessOrEqual_iff(X,a) ↔ Dj_small_d(w,a,X))⟫

set_predicate SizeCriterion / sizeCriterion_m () in M using (kp_pair_l p), p, p.1 :=
  ⟪∀ w a t, Formula.satisfies_isOmega_iff(w) → Dj_core_d(w,a) → hartogs_sat_l(t,a) →
    (CoreHartogs(w,t,a) ↔ CoreSizeAgreement(w,a))⟫

set_predicate SingularSizes / singularSizes_m () in M using (kp_pair_l p), p, p.1 :=
  ⟪∀ w a, Formula.satisfies_isOmega_iff(w) →
    (Formula.satisfies_isCardinal_iff(a) ∧ ∃ ν ∈ a, Formula.satisfies_isCofinality_iff(ν,a)) →
    CoreSizeAgreement(w,a)⟫

end

def sizeCriterion : Sentence := ⟨sizeCriterion_m,sizeCriterion_m_freeClosed⟩
def singularSizes : Sentence := ⟨singularSizes_m,singularSizes_m_freeClosed⟩

theoremₛ sizeCriterion_iff (Z : M.Models ZF) :
    M.SatisfiesSentence sizeCriterion ↔ SizeCriterion (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed sizeCriterion f).symm.trans
    (sizeCriterion_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ singularSizes_iff (Z : M.Models ZF) :
    M.SatisfiesSentence singularSizes ↔ SingularSizes (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed singularSizes f).symm.trans
    (singularSizes_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

section
variable (C : M.Models ZFC) {w a t : M.Domain} (hw : M.IsOmega w)
local_alias "Z" => ZFC.models_zf_l C
local_alias "p" => ZF.modelsKP Z
local_alias "D" => dj_core_model_l Z w
local_alias "W" => dj_core_zf_l Z hw
include hw

theoremₛ size_criterion (core : Dj_core_d p w a) (ht : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP Z)) t a) :
    CoreHartogs p w t a ↔ CoreSizeAgreement p w a := by
  constructor
  · intro h X cx
    let u : D.Domain := ⟨t,dj_core_ordinal_l Z _ ht.1⟩
    let b : D.Domain := ⟨a,core⟩
    let Y : D.Domain := ⟨X,cx⟩
    have im := dj_core_inner_l Z w
    have test := (coreHartogs_iff Z hw (a := b) (t := u)).mp h
    have compare := width_iff W Z Subtype.val im.inj im.full (B := Y) (dj_core_zfc_l C hw) test ht
    exact ⟨fun le => dj_core_small_l Z hw (compare.mpr le),
      fun sm => compare.mp (dj_small_core_l Z hw (a := Y) (d := b) sm)⟩
  · intro h
    exact ⟨ht.1,fun x ox => (ht.2 x ox).trans (h x (dj_core_ordinal_l Z _ ox))⟩

theoremₛ sizes_of_singular (no : ¬ Im_measurable_d Z) (sing : M.IsSingularCardinal (kp_pair_l (ZF.modelsKP Z)) a) :
    CoreSizeAgreement p w a := by
  obtain_dep ⟨θ,ht⟩ := ZF.exists_hartogsNumber Z (kp_pair_l (ZF.modelsKP Z)) a
  let b : D.Domain := ⟨a,dj_core_ordinal_l Z _ sing.1.1⟩
  let u : D.Domain := ⟨θ,dj_core_ordinal_l Z _ ht.1⟩
  exact (size_criterion C hw b.property ht).mp ((coreHartogs_iff Z hw (a := b) (t := u)).mpr
    (dj_singular_successor_l C hw no (a := b) (t := u) sing ht))

end

theoremₛ sizeCriterion_derives : Derives ZFC sizeCriterion := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  apply (sizeCriterion_iff (ZFC.models_zf_l C)).mpr
  exact fun _ _ _ hw => size_criterion C hw

theoremₛ singularSizes_derives : Derives noMeasurableTheory singularSizes := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C,no⟩ := models_iff.mp h
  apply (singularSizes_iff (ZFC.models_zf_l C)).mpr
  exact fun _ _ hw => sizes_of_singular C hw no

end InfinitaryCombinatorics.DoddJensen
