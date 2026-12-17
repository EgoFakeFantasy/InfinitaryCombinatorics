import PromiseCover

/-! The one-step covers and the preservation laws in the ZFC sentence calculus. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Stem.Limit
variable {C R : BinarySchema 1} {w A T b : M.Domain}

def HasCover (C R : BinarySchema 1) : Prop :=
  ∀ (N : Structure.{u}) (z : N.Models ZFC) (w A T b : N.Domain), N.IsOmega w →
    Order_d C R (pairing z) w A T b → Preord_d N A T → Frechet.Sigma_d (pairing z) w A T

theoremₛ ed : HasCover.{u} natStemTest diffTest :=
  fun _ z _ _ _ _ => ed_sigma z

theoremₛ anti : HasCover.{u} antiStemTest avoidTest :=
  fun _ z _ _ _ _ => anti_sigma z

theoremₛ sigma_order (ordered : Definable.Ordered.{u} (formula C R)) (cover : HasCover.{u} C R) :
    ∀ (N : Structure.{u}) (z : N.Models ZFC) (η : Env N 3),
      Formula.satisfies η (formula C R).code.erase → ∀ w, N.IsOmega w →
        Cond_order_d N (η.bound 1) (η.bound 2) (η.bound 1) ∧
        Frechet.Sigma_d (pairing z) w (η.bound 1) (η.bound 2) := by
  intro N z η sat w hw
  obtain_dep ⟨v,hv,pos⟩ := (formula_iff z C R η).mp sat
  have eq := Structure.IsOmega.eq_l z.1 hv hw
  subst v
  have pre := (ordered.valid N z η sat).1
  refine ⟨⟨pre.1,pre.2,?_⟩,cover N z w _ _ _ hw pos pre⟩
  intro p _ bad
  obtain_dep ⟨_,_,_,_,edge,_⟩ := pos
  exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l z)) _ ((edge _ _).mp bad).2.1).elim

theoremₛ step (ordered : Definable.Ordered.{u} (formula C R)) (cover : HasCover.{u} C R) :
    WeakBounding.Step.{u} (formula C R) :=
  Frechet.step _ ordered (sigma_order ordered cover)

variable (I : kpair_convention_l.Interpretation M) (θ : BinarySchema 1) in
set_predicate HasSigma_d / hasSigma_m () bound in M using I, θ :=
  ⟪∀ w A T b, Formula.satisfies_isOmega_iff(w) → binary_pred_anchor_l(rowₛ[T],A,b,w) →
    Frechet.sigma_sat_l(w,A,T)⟫

noncomputable def predicate (C R : BinarySchema 1) : BinarySchema 1 :=
  { code := (formula C R).code }

noncomputable def sentence (C R : BinarySchema 1) : Sentence :=
  ⟨hasSigma_m (predicate C R),hasSigma_m_freeClosed _⟩

theoremₛ derives (ordered : Definable.Ordered.{0} (formula C R)) (cover : HasCover.{0} C R) :
    Derives ZFC (sentence C R) := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (hasSigma_sat_l (pairing z) (predicate C R) z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
  intro w A T b hw pos
  let ρ : Env N 1 := ⟨Surface.sp_cons T Fin.elim0,fun _ => w⟩
  let η := (ρ.push A).push b
  have sat := (BinarySchema.denote_iff (predicate C R) ρ A b).mp pos
  obtain_dep ⟨v,hv,valid⟩ := (formula_iff z C R η).mp sat
  have eq := Structure.IsOmega.eq_l z.1 hv hw
  subst v
  exact cover N z w A T b hw valid (ordered.valid N z η sat).1

end Stem.Limit

open Stem

theoremₛ EventuallyDifferent.derives_sigma_frechet :
    Derives ZFC (Limit.sentence natStemTest diffTest) :=
  Limit.derives EventuallyDifferent.ordered Limit.ed

theoremₛ AntiLocalization.derives_sigma_frechet :
    Derives ZFC (Limit.sentence antiStemTest avoidTest) :=
  Limit.derives AntiLocalization.ordered Limit.anti

theoremₛ EventuallyDifferent.derives_weak_iteration :
    Derives ZFC (WeakBounding.forced EventuallyDifferent.formula) :=
  WeakBounding.derives _ EventuallyDifferent.chain (Limit.step EventuallyDifferent.ordered Limit.ed)

theoremₛ AntiLocalization.derives_weak_iteration :
    Derives ZFC (WeakBounding.forced AntiLocalization.formula) :=
  WeakBounding.derives _ AntiLocalization.chain (Limit.step AntiLocalization.ordered Limit.anti)

end InfinitaryCombinatorics.CountableSupport
