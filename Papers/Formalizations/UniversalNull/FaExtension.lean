import Formalizations.UniversalNull.FibreInside
import Formalizations.UniversalNull.QuotientExtension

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

include hw od oc pr hb top in
theoremₛ lift_order_price (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (fa : Fa_d pairs w D V b C S f) (reg : Regular_d M D V B T z)
    (alg : BooleanZF.Cba_d pairs B T z) (prob : Probability_d pairs w B T z j) :
    ∃ A R L U F, Regular_d M C S A R z ∧ BooleanZF.Cba_d pairs A R z ∧
      Embedding_d pairs C f B T z A R L U ∧ Probability_d pairs w A R z F ∧
      ∀ x y r s, ent x y L → ent x r j → ent y s F → ValueEq_d M r s := by
  obtain_dep ⟨A,R,o,fam,empty,ord,big⟩ := ropen_completion_l zf oc
  have eq := Z.1.eq_of_same_members o z fun x =>
    ⟨fun h => (empty x h).elim,fun h => (reg.2.1 x h).elim⟩
  subst o
  have ro : Regular_d M C S A R z := ⟨fam,empty,ord⟩
  obtain_dep ⟨L,U,emb⟩ := cylinder_in_model Z C S D V f B T z A R oc od pr reg ro alg big
  obtain_dep ⟨F,pF,agree⟩ := quotient_extension Z enum onto w D V b B T z A R z L j
    hw od hb top reg alg big emb.1 emb.2.2.1 (fa _ _ _ _ _ _ _ reg alg ro big emb) prob
  exact ⟨A,R,L,U,F,ro,big,emb,pF,agree⟩

include hw od oc pr hb top in
theoremₛ fa_upward (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (fa : Fa_d pairs w D V b C S f) (price : OrderPrice_d pairs w D V) :
    OrderPrice_d pairs w C S := by
  obtain_dep ⟨B,T,z,j,reg,alg,prob⟩ := price
  obtain_dep ⟨A,R,_,_,F,ro,big,_,pF,_⟩ :=
    lift_order_price Z hw od oc pr hb top enum onto fa reg alg prob
  exact ⟨A,R,z,F,ro,big,pF⟩

include hw od oc pr hb top in
theoremₛ fa_transitive (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ou : Cond_order_d M U R U) (pg : Projection_d pairs U R C S g)
    (hc : M.mem c C) (high : ∀ p, M.mem p C → ent p c S)
    (first : Fa_d pairs w D V b C S f) (second : Fa_d pairs w C S c U R g)
    (ph : Projection_d pairs U R D V h) (comp : Composite_d M g f h) :
    Fa_d pairs w D V b U R h := by
  apply force_paid Z od ou ph hb top enum onto
  intro Ω gen e chk inj full Γ trace
  have ez := preserves_zfc_l od Z gen
  obtain_dep ⟨P',S',src,op,small,price⟩ :=
    (pays_iff Z od oc pr hb top enum onto).mpr first _ gen e chk inj full _ trace
  obtain_dep ⟨Q',dst⟩ := quotient_domain Z ez e inj full trace U h
  obtain_dep ⟨R',large,oq⟩ := quotient_order Z ez e inj full dst ou
  obtain_dep ⟨F,pf,fa,_⟩ := price_inside Z od oc pr gen hb top e chk inj full src op small
    ou pg comp hc high dst oq large enum onto second
  obtain ⟨hc',high'⟩ := quotient_top Z pr gen e src op hc high
  obtain_dep ⟨lst,all⟩ := extension_countable_l zf (B := D) (R := V) (z := D) (G := Ω) enum onto
  have hn := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  exact ⟨Q',R',dst,oq,large,fa_upward ez hn small large pf hc' high' lst all fa price⟩

include hw od oc pr hb top in
theoremₛ fa_compose (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ou : Cond_order_d M U R U) (pg : Projection_d pairs U R C S g)
    (hc : M.mem c C) (high : ∀ p, M.mem p C → ent p c S)
    (first : Fa_d pairs w D V b C S f) (second : Fa_d pairs w C S c U R g) :
    ∃ h, Projection_d pairs U R D V h ∧ Composite_d M g f h ∧ Fa_d pairs w D V b U R h := by
  obtain_dep ⟨h,ph,comp⟩ := Insertion.compose Z pg pr
  exact ⟨h,ph,comp,fa_transitive Z hw od oc pr hb top enum onto ou pg hc high
    first second ph comp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
