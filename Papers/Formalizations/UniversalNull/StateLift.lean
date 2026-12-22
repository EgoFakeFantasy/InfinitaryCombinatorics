import Formalizations.UniversalNull.ChooseRate
import Formalizations.UniversalNull.FlatAgreement
import Formalizations.UniversalNull.CarryMap

/-! One full random lift of a named state. It extends the old state on the actual column, with equality of all forced support tests. -/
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
open Forest Insertion BooleanZF Samples Samples.Pricing Samples.Average Samples.Disintegration Birth RandomInput
variable {Φ Ψ χ Δ Λ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
open YesMetaZFC.SetTheory.InnerModel
variable (od : Cond_order_d M B R B) (hb : M.mem b B)
    (top : ∀ p, M.mem p B → ent p b R)
local_alias "atB" => extension_l M zf B R B
local_alias "valB" => Qval_d M B R B
local_alias "ip" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
variable {H₀ z₀ D₀ F₀ : M.Domain}
variable (stage : RandomStage_d pairs w P B R b K₀ H₀ z₀ A T t W C S c f D₀ V₀ F₀ E k Ψ Φ)
    (nt : NamedCharge_d M w B R b Y L o σ)
    (ready : PricePersists_d M w K H z D V F I J h g Λ Δ X χ Y L o δ j B R b)
    (rated : RatedName_d M B R b A T t σ s w K H z D V F I J h g Λ Δ X χ Y L o δ j)
variable {I₀ J₀ : M.Domain}
    (part : PositivePart_d M D₀ V₀ z₀ I₀ J₀)
    (sec : ProjectSection_d pairs I₀ J₀ B R l Φ)
    (flat : FlatStage_d pairs B R C S D₀ V₀ z₀ I₀ J₀ s u)
    (cols : Inclusion_d pairs Y L o D V z j)
    (map : Nmap_d M Φ σ v)
open Samples.Average

variable (L₀ : kpair_convention_l.Interpretation M) in
set_predicate StateLift_d / stateLift_m (B R b A T t C S D₀ V₀ z₀ I₀ J₀ σ u w K H z D V F I J h g Λ Δ X χ Y L o δ j)
    in M using L₀ :=
  ⟪name_sat_l(I₀,u) ∧ ∃ s, ratedName_sat_l(B,R,b,A,T,t,σ,s,w,K,H,z,D,V,F,I,J,h,g,Λ,Δ,X,χ,Y,L,o,δ,j) ∧
    flatStage_sat_l(B,R,C,S,D₀,V₀,z₀,I₀,J₀,s,u)⟫

variable (lift : StateLift_d pairs B R b A T t C S D₀ V₀ z₀ I₀ J₀ σ u w K H z D V F I J h g Λ Δ X χ Y L o δ j)

include hw py onto stage part nt ready in
theoremₛ state_lift : ∃ u, StateLift_d pairs B R b A T t C S D₀ V₀ z₀ I₀ J₀ σ u w K H z D V F I J h g Λ Δ X χ Y L o δ j := by
  obtain_dep ⟨s,spec⟩ := choose_rate Z hw py enum onto stage nt ready
  obtain_dep ⟨u,name,code⟩ := flatten_stage Z stage part s
  exact ⟨u,name,s,spec,code⟩

include hw py stage part onto nt lift in
theoremₛ lift_charge : NamedCharge_d M w I₀ J₀ C D V z u := by
  obtain_dep ⟨nu,s,rule,code⟩ := lift
  apply flat_charge Z hw py stage part enum onto code rule.1 nu
  intro Ω gs gb ι Q' L' P' vals v sv
  obtain_dep ⟨σ',vσ⟩ := name_value_l (R := R) (z := B) (U := Ω) nt.1
  exact (read_rated Z stage.1 rule gs gb ι vals vσ sv).2.1

include hw py stage part onto sec map nt lift in
theoremₛ lift_agreement : NamedAgreement_d M I₀ J₀ C v j u := by
  obtain_dep ⟨nu,s,rule,code⟩ := lift
  obtain ⟨oi,hc,hi⟩ := full_stage_order Z stage part
  have nv := nmap_name_l M zf (fun _ _ xy => sec.2.1.output_mem_of_pairMember xy) map
  apply force_agreement Z oi hc hi enum onto nv nu
  intro α₀ ga e ce _ _ x' y' vx uy
  obtain_dep ⟨Ω,gen,gb,ι,Q',L',P',vals,Ξ,gg,rfl⟩ := factor_filter Z stage enum onto part ga
  obtain_dep ⟨σ',vσ⟩ := name_value_l (R := R) (z := B) (U := Ω) nt.1
  obtain_dep ⟨v',sv⟩ := name_value_l (R := R) (z := B) (U := Ω) rule.1
  obtain_dep ⟨a,ca,ag⟩ := (read_rated Z stage.1 rule gen gb ι vals vσ sv).2.2.1
  exact flat_agrees Z hw py gen gb ι gg stage part vals code sv sec map nt e ce vσ ca ag vx uy

include hw py stage part onto sec nt lift cols in
theoremₛ state_lift_hits : SameHits_d M B R b σ I₀ J₀ C u l j := by
  obtain ⟨oi,hc,hi⟩ := full_stage_order Z stage part
  obtain_dep ⟨v,map⟩ := nmap_exists_l M zf Φ σ
  have ag := lift_agreement Z hw py enum onto stage nt part sec map lift
  have nu := lift_charge Z hw py enum onto stage nt part lift
  exact same_hits Z hw stage.1 stage.2.1 stage.2.2.1 enum onto nt oi hc hi cols sec.1 sec.2 nu map ag

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
