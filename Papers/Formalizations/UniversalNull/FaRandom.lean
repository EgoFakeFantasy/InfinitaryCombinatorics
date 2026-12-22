import Formalizations.UniversalNull.FaStep
import Formalizations.UniversalNull.RandomProbability
import Formalizations.UniversalNull.RandomStage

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

open RandomInput

include hw od oc pr top in
theoremₛ fa_random (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (names : FactorNames_d M D V A T t) (step : Two_step_d M D V D b A T W C S)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s) :
    Fa_d pairs w D V b C S f := by
  apply fa_step Z od oc pr top enum onto step names.2.1 coord
  intro Ω gs gb e _ inj full A' T' va vt
  have ez := preserves_zfc_l od Z gs
  have hz := ZFC.models_zf_l ez
  obtain_dep ⟨t',vh⟩ := name_value_l (R := V) (z := D) (U := Ω) names.2.2.1
  obtain_dep ⟨w',hw',random,_⟩ := read_random Z od names gs step.base gb va vt vh
  have hn := image_omega_kp_l e inj full zf (ZF.modelsKP hz) hw
  have eq := ez.1.eq_of_same_members w' (e w) (fun i => ⟨hw'.2 _ hn.1 i,hn.2 _ hw'.1 i⟩)
  subst w'
  have order := random.2.2.1
  obtain_dep ⟨K,R,z,fam,empty,ord,cba⟩ := ropen_completion_l hz order
  have reg : Regular_d (atD Ω) A' T' K R z := ⟨fam,empty,ord⟩
  obtain_dep ⟨_,_,_,_,g,_,_,_,_,_,prob,_⟩ :=
    randomProbability_in_model ez _ _ _ _ _ _ _ hn random reg cba
  exact ⟨order,K,R,z,g,reg,cba,prob⟩

include hw in
theoremₛ random_stage_fa (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {Λ Φ : M.Domain} (stage : RandomStage_d pairs w P D V b X Y z A T t W C S c f K R F U L Λ Φ) :
    Fa_d pairs w D V b C S f := by
  obtain ⟨od,_,top,_,_,names,_,step,oc,_,_,_,_,pr,coord,_⟩ := stage
  exact fa_random Z hw od oc pr top enum onto names step coord

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
