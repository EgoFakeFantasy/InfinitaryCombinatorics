import Formalizations.UniversalNull.BalancedPair
import Formalizations.UniversalNull.RealizeCharge
import Formalizations.UniversalNull.AvailableSection
import Formalizations.UniversalNull.PanelSwap

/-! Evaluate the symmetric pair for any new charge on the checked algebra, without any countable additivity assumption on that charge. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
variable {Q₂ u₂ Z₁ L₁ O₁ Ω φ κ : M.Domain}
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (table₂ : ActualTable_d zf w I J b₂ W₂ t₂ A₂ T₂ D₂ F₂ z V₂ K₂ Q₂ X₂)
    (cols : PriceColumns_d pairs D V z I J K₂ H₂ z D₂ V₂ F₂ Φ₂ δ j)
    (ord : Cond_order_d M N O N) (hb : M.mem a N) (top : ∀ p, M.mem p N → ent p a O)
    (nt : NamedCharge_d M w N O a K H z τ)
    (nu : NamedCharge_d M w N O a D V z u)
    (nv : NamedCharge_d M w N O a K₂ H₂ z v)
    (nt₂ : NamedCharge_d M w N O a D₂ V₂ z u₂)
    (sect : SectionView Z ord w a K H z X τ u)
    (pull : NamedCompositeView Z (D := N) (V := O) a u δ v)
    (sect₂ : SectionView Z ord w a K₂ H₂ z X₂ v u₂)
    (sw : Cbh_d pairs D₂ V₂ z D₂ V₂ z s)
variable (balanced : ∀ γ, Charge_d pairs w K H z γ →
      BalancedPair_d pairs w K H z D V K₂ H₂ D₂ V₂ X X₂ δ s γ)
    {Γ : M.Domain → Prop} (gs : Generic_d M N O N Γ)
local_alias "ext" => extension_l M zf N O N Γ
local_alias "ez" => preserves_zfc_l ord Z gs
local_alias "ip" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
variable (ι : M.Domain → (ext).Domain)
    (chk : ∀ x t, Check_d M a x t → Qval_d M N O N Γ t (ι x))
    (inj : Function.Injective ι)
    (full : ∀ x v, (ext).mem v (ι x) ↔ ∃ y, M.mem y x ∧ ι y = v)

include hw py onto stage stage₂ table table₂ cols hb top sw balanced chk inj full in
theoremₛ balanced_extension {γ' : (ext).Domain}
    (charge : Charge_d (ip ez) (ι w) (ι K) (ι H) (ι z) γ') :
    BalancedPair_d (ip ez) (ι w) (ι K) (ι H) (ι z) (ι D) (ι V) (ι K₂) (ι H₂) (ι D₂) (ι V₂)
      (ι X) (ι X₂) (ι δ) (ι s) γ' := by
  have st := stage
  have st₂ := stage₂
  obtain_dep ⟨_,hc,_,reg,base,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  obtain_dep ⟨_,_,_,_,ba₂,_⟩ := st₂
  have ne : ∃ x, M.mem x K ∧ x ≠ z :=
    ⟨B,(reg.1 B).mpr (full_open Z B R),fun eq => reg.2.1 b (eq ▸ hc)⟩
  obtain_dep ⟨τ,nt,vt⟩ := realize_charge Z hw base ord enum onto hb top ne gs ι chk charge
  have ready := available_section Z hw py stage table enum onto ord hb
  obtain_dep ⟨u,nu,sect⟩ := choose_section Z ord enum onto hb top nt ready
  obtain_dep ⟨v,nv,pull,_⟩ := named_restriction Z ord hb top ba₂.toBoolean_d alg.toBoolean_d
    cols.1.toBh_d nu enum onto
  have ready₂ := available_section Z hw py stage₂ table₂ enum onto ord hb
  obtain_dep ⟨u₂,nt₂,sect₂⟩ := choose_section Z ord enum onto hb top nv ready₂
  have swap := swap_by_panels Z hw enum onto stage stage₂ table table₂ cols ord hb top
    nt nu nv nt₂ sect pull sect₂ sw balanced
  obtain_dep ⟨u',vu⟩ := name_value_l (R := O) (z := N) (U := Γ) nu.1
  obtain_dep ⟨v',vv⟩ := name_value_l (R := O) (z := N) (U := Γ) nv.1
  obtain_dep ⟨u₂',vu₂⟩ := name_value_l (R := O) (z := N) (U := Γ) nt₂.1
  have pu := read_charge Z ord gs hb top ι chk nu vu
  have pv := read_charge Z ord gs hb top ι chk nv vv
  have p₂ := read_charge Z ord gs hb top ι chk nt₂ vu₂
  refine ⟨u',v',u₂',pu,sect Γ gs ι chk inj full _ _ vt vu,pv,?_,p₂,
    sect₂ Γ gs ι chk inj full _ _ vv vu₂,?_⟩
  · intro x y i k xy xi yk
    have xk := (pull _ gs ι chk inj full _ _ vu vv _ _).mpr ⟨y,xy,yk⟩
    obtain rfl := pv.1.choose_spec.2.1.2 _ _ _ xi xk
    exact same_digit_value ez (pu.2.1 _ _ yk).1
  intro x y i k xy xi yk
  obtain_dep ⟨m,ym,im⟩ := read_agreement Z ord hb top swap _ gs ι chk inj full _ _ vu₂ vu₂ _ _ _ xy xi
  exact p₂.1.choose_spec.2.1.2 _ _ _ ym yk ▸ im

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
