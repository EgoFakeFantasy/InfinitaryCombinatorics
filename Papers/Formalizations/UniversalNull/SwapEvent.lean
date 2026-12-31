import Formalizations.UniversalNull.PricedEvent
import Formalizations.UniversalNull.ChartExchange

/-! Interchanging both masks and arguments interchanges the surviving events in the target algebra. -/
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
variable {k₀ : M.Domain}

variable {χ' χ₂' χ₃' m' r₀' r₁' : M.Domain}
    (act' : InputChange_d pairs P D V z Φ Ψ m' r₀' χ')
    (act₂' : InputChange_d pairs P D₂ V₂ z Φ₂ Ψ₂ m' r₁' χ₂')
    (idle₂' : ∀ x y, ent x y j → ent y y χ₂')
    (second' : Cbh_d pairs D₂ V₂ z D₂ V₂ z χ₃')
    (comm' : ∀ p q a d, ent p q χ' → ent p a j → ent q d j → ent a d χ₃')
    (idle' : ∀ p a, ent p a g → ent a a χ₃')
    (fresh' : ∀ p q a d, ent p q χ' → ent p a g → ent q d g → ent a d χ₂')

include hw py onto bs stage part stage₂ cols basis mask mask₂ path sw flip act act₂ idle₂ second comm idle fresh
  act' act₂' idle₂' second' comm' idle' fresh' in
theoremₛ mixed_swap_event (xy : ent x y s)
    (ev : PricedEvent_d pairs h₀ D₂ V₂ h₂ j χ₂ χ₃' i k₀ x d)
    (ev' : PricedEvent_d pairs h₀ D₂ V₂ h₂ j χ₂' χ₃ k₀ i y e) : ent d e s := by
  obtain_dep ⟨a,b,c,r,v,l,ia,kb,ac,xr,rv,ml,md⟩ :=
    priced_form Z hw py enum onto bs stage part stage₂ basis mask mask₂ path act₂ second' idle' ev
  obtain_dep ⟨a',b',c',r',v',l',ka,ib,ac',yr,rv',ml',me⟩ :=
    priced_form Z hw py enum onto bs stage part stage₂ basis mask mask₂ path act₂' second idle ev'
  have vv := mixed_chart_exchange Z hw py enum onto stage part stage₂ cols path sw flip act act₂ idle₂
    second comm idle fresh act' act₂' idle₂' second' comm' idle' fresh' _ _ _ _ _ _ xy xr rv yr rv'
  have transported := fun {i x v} (ix : ent i x h₀) (iv : ent i v h₂) =>
    coincident_masks Z hw py enum onto bs stage part stage₂ basis mask mask₂ path ix iv
  have bc := (flip _ _ _ (transported ka kb) ac').1
  have cb := (flip _ _ _ (transported ia ib) ac).2
  obtain_dep ⟨t,_,lt⟩ := sw.function.2.2 _ ml.1
  obtain_dep ⟨q,hq,dq⟩ := sw.function.2.2 _ md.1
  have mt := sw.meet _ _ _ _ _ _ vv bc lt ml
  have mq := sw.meet _ _ _ _ _ _ lt cb dq md
  have eqv p (hp : M.mem p D₂) : M.PairMember pairs p q V₂ ↔ M.PairMember pairs p e V₂ := by
    rw [mq.2 _ hp,mt.2 _ hp,me.2 _ hp,ml'.2 _ hp]
    exact ⟨fun ⟨⟨u,w⟩,v⟩ => ⟨⟨u,v⟩,w⟩,fun ⟨⟨u,v⟩,w⟩ => ⟨⟨u,w⟩,v⟩⟩
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := stage₂
  have eq := alg.order.antisymm _ _ hq me.1 ((eqv _ hq).mp (alg.order.refl _ hq))
    ((eqv _ me.1).mpr (alg.order.refl _ me.1))
  exact eq ▸ dq

include hw py onto bs stage part stage₂ cols basis mask mask₂ path sw flip act act₂ idle₂ second comm idle fresh in
theoremₛ swap_event (xy : ent x y s)
    (ev : PricedEvent_d pairs h₀ D₂ V₂ h₂ j χ₂ χ₃ i k₀ x d)
    (ev' : PricedEvent_d pairs h₀ D₂ V₂ h₂ j χ₂ χ₃ k₀ i y e) : ent d e s := by
  exact mixed_swap_event Z hw py enum onto bs stage part stage₂ cols basis mask mask₂ path sw flip
    act act₂ idle₂ second comm idle fresh act act₂ idle₂ second comm idle fresh xy ev ev'

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
