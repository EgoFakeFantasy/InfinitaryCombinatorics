import Formalizations.UniversalNull.FlatStage
import Formalizations.UniversalNull.StateImage
import Formalizations.UniversalNull.ForceCharge

/-! Charge values and strict positivity are read in the actual second generic, including new random conditions. -/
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
open Forest Insertion BooleanZF
variable {Φ Ψ Λ : M.Domain} {Ω : M.Domain → Prop}
    (od : Cond_order_d M B R B) (gen : Generic_d M B R B Ω)
    (gb : Ω b)
    (step : Two_step_d M B R B b A T W C S) (oc : Cond_order_d M C S C)
local_alias "firstM" => extension_l M zf B R B Ω
variable (ι : M.Domain → (firstM).Domain)
    (chk : ∀ x s, Check_d M b x s → Qval_d M B R B Ω s (ι x))
    {Q' L' P' : (firstM).Domain}
    (va : Qval_d M B R B Ω A Q') (vt : Qval_d M B R B Ω T L')
    (ord : Cond_order_d firstM Q' L' Q')
    {Ξ : (firstM).Domain → Prop} (gg : Generic_d firstM Q' L' Q' Ξ)
local_alias "twoM" => extension_l firstM (preserves_zf_l od zf gen) Q' L' Q' Ξ
local_alias "both" => Compose_generic_d M B R B C Ω Ξ
local_alias "jointM" => extension_l M zf C S C both
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (vals : FactorValue Z B R b A T t Ω ι Q' L' P')
local_alias "input" => InputFilter Z B R D Ω Ξ
local_alias "outM" => extension_l M zf I J I input
local_alias "pform" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
open Samples Samples.Pricing Samples.Disintegration
local_alias "ez" => preserves_zfc_l od Z gen
local_alias "jointord" => (full_stage_order Z stage part).1
variable (flat : FlatStage_d pairs B R C S D V z I J s u)
    {v' : (firstM).Domain} (sv : Qval_d M B R B Ω s v')
    (nt : NamedCharge_d firstM (ι w) Q' L' P' (ι Y) (ι L) (ι o) v')

include od hw py gen gb stage part vals flat sv gg nt in
theoremₛ flat_charge_value (j : M.Domain → (outM).Domain)
    (cj : ∀ x a, Check_d M C x a → Qval_d M I J I input a (j x))
    {d : (outM).Domain} (ud : Qval_d M I J I input u d) :
    Charge_d (pform (preserves_zfc_l jointord Z
      (input_generic Z gen vals.2.2.2.1 vals.2.2.2.2.1 gb stage part gg)))
      (j w) (j Y) (j L) (j o) d ∧
    ∀ x, ChargeHit_d outM d (j x) ↔
      ∃ q, Ξ q ∧ ChargeAt_d firstM Q' L' P' v' (ι x) q := by
  obtain_dep ⟨_,_,rnd⟩ := factor_random Z hw py gen gb stage ι vals
  have second := rnd.2.2.1
  have hp := rnd.2.1.2.1
  have high := rnd.2.2.2.2
  obtain_dep ⟨q,gq⟩ := gg.inhabited
  have gp := gg.upward _ _ gq hp (high _ (gg.proper _ gq).1)
  obtain_dep ⟨r,cr,_,_⟩ := check_map_l second (ZFC.models_zf_l ez) gg gp
  obtain_dep ⟨a,va⟩ := name_value_l (R := L') (z := Q') (U := Ξ) nt.1
  obtain_dep ⟨m,rel,_,mo,base,img⟩ := flat_stage_value Z od gen gb ι second gg stage part vals flat sv va
  obtain rfl := qval_unique_l ud img
  have gi := input_generic Z gen vals.2.2.2.1 vals.2.2.2.2.1 gb stage part gg
  obtain ⟨oi,hc,hi⟩ := full_stage_order Z stage part
  obtain_dep ⟨i,ii⟩ := gi.inhabited
  have gc := gi.upward _ _ ii hc (hi _ (gi.proper _ ii).1)
  have same x : j x = m (r (ι x)) := (gval_check_map_l oi zf gi gc j cj _ _).mp
    ((base _ _).mp ((gval_check_map_l second (ZFC.models_zf_l ez) gg gp r cr _ _).mpr rfl))
  have Z₂ := preserves_zfc_l second ez gg
  have Z₃ := preserves_zfc_l oi Z gi
  refine ⟨?_,?_⟩
  · rw [same,same,same,same]
    exact charge_image Z₂ Z₃ m mo rel (read_charge ez second gg hp high r cr nt va)
  intro x
  rw [same]
  exact (charge_hit_image Z₂ Z₃ m mo rel).symm.trans
    (charge_hit_truth ez second gg hp r cr _ va).symm

def FactorCharge (w B R b A T t Y L o s : M.Domain) :=
  ∀ Ω, Generic_d M B R B Ω → Ω b →
    ∀ ι Q' L' P', FactorValue Z B R b A T t Ω ι Q' L' P' →
    ∀ v, Qval_d M B R B Ω s v →
      NamedCharge_d (extension_l M zf B R B Ω) (ι w) Q' L' P' (ι Y) (ι L) (ι o) v

include hw py stage part onto flat in
theoremₛ flat_charge (ns : Name_d M B s) (nu : Name_d M I u)
    (live : FactorCharge Z w B R b A T t Y L o s) : NamedCharge_d M w I J C Y L o u := by
  obtain ⟨oi,hc,hi⟩ := full_stage_order Z stage part
  apply force_charge Z oi hc hi enum onto nu
  intro α₀ ga j cj _ _ d ud
  obtain_dep ⟨Ω,gen,gb,ι,Q',L',P',vals,Ξ,gg,rfl⟩ := factor_filter Z stage enum onto part ga
  obtain_dep ⟨v,sv⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
  have nt := live _ gen gb _ _ _ _ vals _ sv
  exact (flat_charge_value Z hw py stage.1 gen gb ι gg stage part vals flat sv nt j cj ud).1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
