import Formalizations.UniversalNull.StateLift
import Formalizations.UniversalNull.SplitGenerics
import Formalizations.UniversalNull.CheckedFloor

/-! A lower bound on the random section gives an actual forcing condition in the completed stage, below the requested old column. -/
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
variable (lift : StateLift_d pairs B R b A T t C S D₀ V₀ z₀ I₀ J₀ σ u w K H z D V F I J h g Λ Δ X χ Y L o δ j)

variable (M : Structure.{u}) in
set_predicate LiftFloor_d / liftFloor_m (w B R b σ I₀ J₀ C u D δ X χ Φ) in M :=
  ⟪∀ x ∈ D, ∀ U y v p i, entry_sat_l(U,y,δ) → markFloor_sat_l(w,X,x,U) →
    entry_sat_l(v,x,χ) → entry_sat_l(p,i,Φ) → chargeAt_sat_l(B,R,b,σ,y,p) →
    ∃ a ∈ I₀, entry_sat_l(a,i,J₀) ∧ chargeAt_sat_l(I₀,J₀,C,u,v,a)⟫

include hw py stage part onto nt lift in
theoremₛ lift_floor : LiftFloor_d M w B R b σ I₀ J₀ C u D δ X χ Φ := by
  intro x hx U y v p i uy floor vx pi hit
  have nu := lift_charge Z hw py enum onto stage nt part lift
  obtain_dep ⟨name,s,rule,code⟩ := lift
  obtain ⟨oi,hc,hi⟩ := full_stage_order Z stage part
  have st := stage
  obtain_dep ⟨od,hb,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ff,_⟩ := st
  have hp := ff.input_mem_of_pairMember pi
  obtain_dep ⟨Ω,gen,gp⟩ := internal_generic_l od enum onto hp (proper Z hp)
  obtain_dep ⟨gb,ι,Q',L',P',vals⟩ := choose_values Z gen stage
  obtain_dep ⟨ez,_,rnd⟩ := factor_random Z hw py gen gb stage ι vals
  obtain_dep ⟨σ',vσ⟩ := name_value_l (R := R) (z := B) (U := Ω) nt.1
  obtain_dep ⟨v',sv⟩ := name_value_l (R := R) (z := B) (U := Ω) rule.1
  have price := read_rated Z od rule gen gb ι vals vσ sv
  have yes := (charge_hit_truth Z od gen hb ι vals.1 y vσ).mp ⟨p,gp,hit⟩
  have edge := image_entry_iff_l ι vals.2.1 vals.2.2.1 (KP.exists_pair kp) ez.1
  obtain_dep ⟨q,hq,paid⟩ := price.2.2.2.1 _ ((image_member_l ι vals.2.1 vals.2.2.1).mpr hx)
    _ _ ((edge _ _ _).mp uy) (checked_floor Z ez ι vals.2.1 vals.2.2.1 floor) yes _ ((edge _ _ _).mp vx)
  obtain_dep ⟨seq,all⟩ := extension_countable_l zf (B := B) (R := R) (z := B) (G := Ω) enum onto
  obtain_dep ⟨Ξ,gg,gq⟩ := internal_generic_l rnd.2.2.1 seq all hq (proper ez hq)
  have ga := input_generic Z gen vals.2.2.2.1 vals.2.2.2.2.1 gb stage part gg
  have gi := (input_column Z gen vals.2.2.2.1 vals.2.2.2.2.1 gb stage gg pi).mpr gp
  have gc := ga.upward _ _ gi hc (hi _ (ga.proper _ gi).1)
  obtain_dep ⟨e,ce,_,_⟩ := check_map_l oi zf ga gc
  obtain_dep ⟨d,ud⟩ := name_value_l (R := J₀) (z := I₀) (U := InputFilter Z B R D₀ Ω Ξ) name
  have support := (flat_charge_value Z hw py od gen gb ι gg stage part vals code sv price.2.1 e ce ud).2
  obtain_dep ⟨a,ga',cost⟩ := (charge_hit_truth Z oi ga hc e ce v ud).mpr
    ((support _).mpr ⟨q,gq,paid⟩)
  obtain_dep ⟨r,gr,ri,ra⟩ := ga.directed _ _ gi ga'
  have hr := (ga.proper _ gr).1
  exact ⟨r,hr,ri,charge_below Z oi hc hi nu enum onto (ga.proper _ ga').1 hr ra cost⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
