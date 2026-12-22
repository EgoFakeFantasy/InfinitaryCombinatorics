import Formalizations.UniversalNull.InputBridge

/-! Factor any positive-stage generic into the base generic and an actual filter for the full random forcing in that extension. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
    (cols : StageColumns_d M B R f D Φ)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A')
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable (vp : Qval_d M B R B Ω t P')
    (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {O' C' L' U' V' : (Ext).Domain}
local_alias "mem'" => image_member_l ι inj all
local_alias "rand" => Full_d tar (ι w) P' A' T'
local_alias "ex" => fun u v => Expand_d (Ext) (ι w) P' (ι u) v
variable (nat : (Ext).IsOmega (ι w)) (random : rand)
variable (part : PositivePart_d M D V z I J)
    {Γ₀ : (Ext).Domain → Prop} (gg : Generic_d Ext A' T' A' Γ₀)
local_alias "atB" => extension_l M zf B R B
local_alias "chosen" => InputFilter Z B R D Ω Γ₀
local_alias "nextExt" => extension_l M zf I J I chosen
local_alias "nextOrd" => part_order Z alg (fun _ h => h) part
variable {σ₀ : M.Domain → Prop} (gc : Generic_d M C S C σ₀)
    (names : FactorNames_d M B R A T t)
    {N₂ : Structure.{u}} (Z₂ : N₂.Models ZFC) (e : M.Domain → N₂.Domain)
variable {α₀ β₀ ξ₀ : M.Domain → Prop}
local_alias "valB" => Qval_d M B R B
local_alias "atI" => extension_l M zf I J I

def FactorValue (B R b A T t : M.Domain) (Ω : M.Domain → Prop)
    (e : M.Domain → (atB Ω).Domain) (Q L X : (atB Ω).Domain) :=
  (∀ x s, Check_d M b x s → valB Ω s (e x)) ∧ Function.Injective e ∧
  (∀ x y, (atB Ω).mem y (e x) ↔ ∃ v, M.mem v x ∧ e v = y) ∧
  valB Ω A Q ∧ valB Ω T L ∧ valB Ω t X

def ReadsStage (M N : Structure.{u}) (e : M.Domain → N.Domain)
    (w Φ Ψ : M.Domain) (Ω α₀ : M.Domain → Prop) (y : N.Domain) :=
  (∀ p i, Entry_d M p i Φ → (α₀ i ↔ Ω p)) ∧
  ∀ U i, Entry_d M U i Ψ → (α₀ i ↔ InTree_d N (e w) (e U) y)

include stage part onto in
theoremₛ factor_filter (ga : Generic_d M I J I α₀) :
    ∃ Ω, Generic_d M B R B Ω ∧ Ω b ∧
      ∃ (ι : M.Domain → (atB Ω).Domain), ∃ Q L X, FactorValue Z B R b A T t Ω ι Q L X ∧
      ∃ Γ, Generic_d (atB Ω) Q L Q Γ ∧ α₀ = InputFilter Z B R D Ω Γ := by
  obtain_dep ⟨od,hb,top,_,_,nm,_,st,oc,_,hc,high,_,_,_,ro,ba,_⟩ := stage
  have oi := part_order Z ba (fun _ h => h) part
  obtain_dep ⟨a,ha⟩ := ga.inhabited
  obtain_dep ⟨j,cj,_,_⟩ := check_map_l oi zf ga ha
  obtain_dep ⟨σ₀,gc,read,_⟩ := open_stage_ground Z ba part oc ro hc high ga ha j cj
  let Ω := First_generic_d M B R σ₀
  have gs := first_generic Z od nm st oc gc
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  have gb := gs.upward _ _ gp hb (top _ (gs.proper _ gp).1)
  obtain_dep ⟨e,ce,full,ei⟩ := check_map_l od zf gs gb
  obtain_dep ⟨Q,vq⟩ := name_value_l (R := R) (z := B) (U := Ω) nm.1
  obtain_dep ⟨L,vl⟩ := name_value_l (R := R) (z := B) (U := Ω) nm.2.1
  obtain_dep ⟨X,vx⟩ := name_value_l (R := R) (z := B) (U := Ω) nm.2.2.1
  have pre := factor_preorder Z od nm st enum onto
  exact ⟨Ω,gs,gb,e,Q,L,X,⟨ce,ei,full,vq,vl,vx⟩,_,
    two_step_second_l od zf st oc pre gc vq vl,
    funext fun Y => propext ((read Y).trans (recover_input Z od st oc ro gc vq vl Y))⟩

variable (values : FactorValue Z B R b A T t Ω ι A' T' P')
include hw py stage gen gb values

theoremₛ factor_random :
    ∃ h : (Ext).Models ZFC, (Ext).IsOmega (ι w) ∧
      Full_d (pairing h) (ι w) P' A' T' := by
  obtain ⟨_,ei,full,va,vt,vp⟩ := values
  obtain_dep ⟨od,hb,_,_,_,nm,_⟩ := stage
  have z := preserves_zfc_l od Z gen
  exact ⟨z,(checked_law Z z ι ei full hw py).1,
    Prefix.read_full_random Z od gen ι hw py nm ei full hb gb va vt vp⟩

include gg onto in
theoremₛ read_input_filter (κ : (Ext).Domain → N₂.Domain)
    (ki : Function.Injective κ) (ka : ∀ a y, N₂.mem y (κ a) ↔ ∃ x, (Ext).mem x a ∧ κ x = y)
    {y : N₂.Domain} (track : Follows κ (ι w) Γ₀ y) :
    ReadsStage M N₂ (κ ∘ ι) w Φ Ψ Ω chosen y := by
  obtain_dep ⟨_,nat,rand⟩ := factor_random Z hw py gen gb stage ι values
  obtain ⟨ce,ei,full,va,vt,vp⟩ := values
  have st := stage
  obtain_dep ⟨od,_⟩ := st
  exact ⟨fun _ _ => input_column Z gen va vt gb stage gg,fun _ _ =>
    input_clopen Z hw py od gen va vt gb stage vp ι ce ei full enum onto nat rand gg κ ki ka track⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
