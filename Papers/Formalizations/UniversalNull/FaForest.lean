import Formalizations.UniversalNull.AcceptedMeets
import Formalizations.UniversalNull.RelativeStep
import Formalizations.UniversalNull.FaStep
import Formalizations.UniversalNull.FibreInside
import Formalizations.UniversalNull.FibreRead

/-! In the prefix extension, price the forest on precisely the surviving labels. Descend that price to the two-step projection. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion BooleanZF Support
open Samples Samples.Pricing RandomInput
variable (ord : Cond_order_d M v L v) (hd : M.mem d v) (top : ∀ p, M.mem p v → ent p d L)
    (os : Cond_order_d M s R s) (hb : M.mem b s) (high : ∀ p, M.mem p s → ent p b R)
    (infima : CompatibleMeets M s R)
    (pr : Projection_d pairs s R v L G) (fa : Fa_d pairs w v L d s R G)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (nt : Name_d M v T) (nh : Name_d M v t)
    (values : ForestValues Z w s G R b v L d A T t ord)
    (step : Two_step_d M v L v d A T U C K) (dst : Cond_order_d M C K C)
    (raw : Projection_d pairs C K v L f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ r, KPair_d M x p r)

include hw ord hd top os hb high infima pr fa onto nt nh values step dst raw coord in
theoremₛ fa_forest : Fa_d pairs w v L d C K f := by
  apply fa_step Z ord dst raw top enum onto step nt coord
  intro Ω gs gd e chk inj full A' T' va vt
  have ez := preserves_zfc_l ord Z gs
  have hz := ZFC.models_zf_l ez
  have hn := image_omega_kp_l e inj full zf (ZF.modelsKP hz) hw
  obtain_dep ⟨t',vh⟩ := name_value_l (R := L) (z := v) (U := Ω) nh
  obtain_dep ⟨Y',trace,P',X',Q',V',pw,sel,rel,hb',oq,sys,oc,_⟩ :=
    values _ gs gd e chk _ _ _ va vt vh
  have live := relative_live Z ez e inj full trace sel
  have op p q (hp : (extension_l M zf v L v Ω).mem (e p) Q')
      (hq : (extension_l M zf v L v Ω).mem (e q) Q') :=
    (rel _ _).trans ((and_iff_right hp).trans ((and_iff_right hq).trans
      (image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 _ _ _).symm))
  have paid := read_paid Z ord os pr gs hd top fa e chk inj full live op oq
  have meets := accepted_meets Z infima pr gs e live op
  obtain ⟨_,great⟩ := quotient_top Z pr gs e live op hb high
  obtain_dep ⟨J',I',H',G',lab⟩ := order_label_trials ez hn oq hb' great meets paid
  obtain_dep ⟨B',S',z',fam,empty,le,alg⟩ := ropen_completion_l hz oc
  obtain_dep ⟨_,_,_,_,_,_,g,_,_,_,_,_,prob,_⟩ :=
    forestProbability_in_model ez _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn pw sys oq hb' ⟨fam,empty,le⟩ alg lab
  exact ⟨oc,B',S',z',g,⟨fam,empty,le⟩,alg,prob⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
