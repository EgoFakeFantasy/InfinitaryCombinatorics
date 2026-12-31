import Formalizations.UniversalNull.ExchangeBack
import Formalizations.UniversalNull.CoincidentColumns

/-! The event left after taking two conditional means can be written with both masks outside the change of chart. -/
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
open Prefix Compression
variable {I₀ J₀ h₀ h₂ Λ g₀ : M.Domain}
    (basis : CellBasis_d pairs w P N O I₀ J₀ z g₀ Λ Θ)
    (mask : MaskColumn_d pairs w P N I₀ Λ B R b t C S D h₀)
    (mask₂ : MaskColumn_d pairs w P N I₀ Λ I J b₂ t₂ C₂ S₂ D₂ h₂)
variable (path : InputPath_d pairs D V z Φ Ψ D₂ V₂ z Φ₂ Ψ₂ Φ g)
    (sw : Cbh_d pairs D₂ V₂ z D₂ V₂ z s)
    (flip : ∀ x v i, ent x v g → ent x i j → ent v i s ∧ ent i v s)
variable {χ χ₂ χ₃ : M.Domain}
    (chart : RealizesChange_d pairs w P U m)
    (act : InputChange_d pairs P D V z Φ Ψ m r₀ χ)
    (act₂ : InputChange_d pairs P D₂ V₂ z Φ₂ Ψ₂ m r₁ χ₂)
    (idle₂ : ∀ x y, ent x y j → ent y y χ₂)
variable (second : Cbh_d pairs D₂ V₂ z D₂ V₂ z χ₃)
    (comm : ∀ p q a d, ent p q χ → ent p a j → ent q d j → ent a d χ₃)
    (idle : ∀ p a, ent p a g → ent a a χ₃)
    (fresh : ∀ p q a d, ent p q χ → ent p a g → ent q d g → ent a d χ₂)

variable (Ξ : kpair_convention_l.Interpretation M) in
set_predicate PricedEvent_d / pricedEvent_m (h₀ D₂ V₂ h₂ j χ₂ χ₃ i k x d) in M using Ξ :=
  ⟪∃ a b c r t l, entry_sat_l(i,a,h₀) ∧ entry_sat_l(k,b,h₂) ∧ entry_sat_l(a,c,j) ∧
    entry_sat_l(x,r,χ₂) ∧ BooleanZF.meet_sat_d(D₂,V₂,r,b,t) ∧ entry_sat_l(t,l,χ₃) ∧
    BooleanZF.meet_sat_d(D₂,V₂,l,c,d)⟫
variable {k₀ : M.Domain}

include hw py onto stage stage₂ cols basis mask mask₂ act₂ second in
theoremₛ priced_event (hi : M.mem i I₀) (hk : M.mem k₀ I₀) (hx : M.mem x D₂) :
    ∃ d, M.mem d D₂ ∧ PricedEvent_d pairs h₀ D₂ V₂ h₂ j χ₂ χ₃ i k₀ x d := by
  have left := complete_mask Z hw py enum onto stage basis mask
  have right := complete_mask Z hw py enum onto stage₂ basis mask₂
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := stage₂
  obtain_dep ⟨a,ha,ia⟩ := left.function.2.2 _ hi
  obtain_dep ⟨b,hb,kb⟩ := right.function.2.2 _ hk
  obtain_dep ⟨c,hc,ac⟩ := cols.2.1.function.2.2 _ ha
  obtain_dep ⟨r,hr,xr⟩ := act₂.1.function.2.2 _ hx
  obtain_dep ⟨t,mt⟩ := alg.meet _ _ hr hb
  obtain_dep ⟨l,hl,tl⟩ := second.function.2.2 _ mt.1
  obtain_dep ⟨d,md⟩ := alg.meet _ _ hl hc
  exact ⟨d,md.1,a,b,c,r,t,l,ia,kb,ac,xr,mt,tl,md⟩

include hw py onto bs stage part stage₂ basis mask mask₂ path act₂ second idle in
theoremₛ priced_form (ev : PricedEvent_d pairs h₀ D₂ V₂ h₂ j χ₂ χ₃ i k₀ x d) :
    ∃ a b c r v l, ent i a h₀ ∧ ent k₀ b h₂ ∧ ent a c j ∧ ent x r χ₂ ∧ ent r v χ₃ ∧
      Meet_d pairs D₂ V₂ v b l ∧ Meet_d pairs D₂ V₂ l c d := by
  obtain_dep ⟨a,b,c,r,t,l,ia,kb,ac,xr,mt,tl,md⟩ := ev
  obtain_dep ⟨v,_,rv⟩ := second.function.2.2 _ (act₂.1.function.output_mem_of_pairMember xr)
  have left := complete_mask Z hw py enum onto stage basis mask
  have right := complete_mask Z hw py enum onto stage₂ basis mask₂
  obtain_dep ⟨y,_,ky⟩ := left.function.2.2 _ (right.function.input_mem_of_pairMember kb)
  have bb := idle _ _ (coincident_masks Z hw py enum onto bs stage part stage₂ basis mask mask₂ path ky kb)
  exact ⟨a,b,c,r,v,l,ia,kb,ac,xr,rv,second.meet _ _ _ _ _ _ rv bb tl mt,md⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
