import Formalizations.UniversalNull.FaUnit
import Formalizations.UniversalNull.RatingOnOpens
import Formalizations.UniversalNull.FaExtension
import Formalizations.UniversalNull.ThreadRates
import Formalizations.UniversalNull.OpenPart

/-! For the path starting at two, the lower positive parts are singletons. Directedness suffices, even before passing to completions. -/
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
open Forest Insertion Samples
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable (line : OrderChain_d pairs θ E A)
local_alias "endpoints" => line.2.2.2.1
local_alias "bond" => line.2.2.2.2.1
local_alias "joins" => line.2.2.2.2.2.1
local_alias "triples" => line.2.2.2.2.2.2
variable (baseLine : OrderChain_d pairs θ B G)
    (threads : ThreadUnion_d pairs θ E A X) (baseSet : ThreadUnion_d pairs θ B G Y)
    (ord : ThreadOrder_d M θ E X R) (lowOrd : ThreadOrder_d M θ B Y S)
local_alias "lowEnds" => baseLine.2.2.2.1
local_alias "lowBond" => baseLine.2.2.2.2.1
variable (maps : ChainMaps_d pairs θ E A B G F)
variable {Δ Γ Λ Φ Ψ Ξ Θ : M.Domain}
variable (tops : SingleRow_d M H)
    (issued : ∀ i, M.mem i θ → ∃ b, ent i b H)
variable (legs : SingleRow_d M J)
    (foot : ∀ i, M.mem i θ → ∃ L I, PriceLeg_d M J i L I)
variable (crown : ∀ i, M.mem i θ → ∀ D V b, OrderAt_d M B i D V → ent i b H →
    M.mem b D ∧ ∀ p, M.mem p D → ent p b V)
    (proj : ∀ i, M.mem i θ → ∀ D V U T f, OrderAt_d M E i D V → OrderAt_d M B i U T →
      ent i f F → Projection_d pairs D V U T f)
    (steps : ∀ j, M.mem j θ → ∀ i, M.mem i j → M.SuccessorOf j i →
      ∀ D V b C S f U T c X R h L I, StackEntry_d M E B F H i D V b C S f →
      StackEntry_d M E B F H j U T c X R h → StackLink_d M A G i j L I →
      StateSquare_d M w D V b C S f U T c X R h L I)
    (cont : ∀ k, M.mem k θ → (∃ i, M.mem i k) → (∀ j, M.mem j k → ∃ i, M.mem i k ∧ M.mem j i) →
      ∀ X R, OrderAt_d M E k X R → ∀ y, M.mem y X → ∃ x, M.mem x X ∧
      ∃ i, M.mem i k ∧ ∃ g I p, PriceLink_d M A i k g I ∧ ent p x I ∧ ent x y R)
variable (high : ThreadLimit_d pairs θ E A X R) (low : ThreadLimit_d pairs θ B G Y T)
    (limitMap : ThreadMap_d pairs θ A G F X Y h)

variable (dir : ∀ i, M.mem i θ → ∀ D V, OrderAt_d M B i D V →
    ∀ p, M.mem p D → ∀ q, M.mem q D → ∃ r, M.mem r D ∧ ent r p V ∧ ent r q V)

include hw baseLine low dir in
theoremₛ directed_limit (hc : M.mem c Y) : OrderPrice_d pairs w Y T := by
  refine directed_order_price Z hw low.2.2 hc ?_ ?_
  · exact fun x y => ⟨fun xy => ⟨((low.2.1 _ _).mp xy).1,((low.2.1 _ _).mp xy).2.1,xy⟩,fun h => h.2.2⟩
  intro x hx y hy
  obtain_dep ⟨i,hi,p,q,⟨D,V,e,hp⟩,⟨_,_,u,hq⟩,tx,ty⟩ := align_threads Z baseLine baseLine low.1 low.1 hx hy
  obtain ⟨rfl,rfl⟩ := same_order_at Z baseLine e u
  obtain_dep ⟨r,hr,rp,rq⟩ := dir _ hi _ _ e _ hp _ hq
  obtain_dep ⟨z,tz⟩ := make_thread Z baseLine hi ⟨D,V,e,hr⟩
  exact ⟨z,(low.1 _).mpr ⟨i,hi,r,⟨D,V,e,hr⟩,tz⟩,
    thread_mono Z baseLine low.1 low.2.1 hi e hr hp tz tx rp,
    thread_mono Z baseLine low.1 low.2.1 hi e hr hq tz ty rq⟩

include hw line baseLine maps tops issued crown proj steps cont high low limitMap dir in
theoremₛ priced_limit (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (lim : ∀ j, M.mem j θ → ∃ i, M.mem i θ ∧ M.mem j i)
    (hi : M.mem i θ) (a : StackEntry_d M E B F H i D V b C S f) (fa : Fa_d pairs w D V b C S f) :
    OrderPrice_d pairs w X R := by
  obtain_dep ⟨bD,top⟩ := crown _ hi _ _ _ a.1 a.2.1
  obtain_dep ⟨c,hc,unit⟩ := leg_top Z baseLine low hi a.1 bD top
  obtain_dep ⟨L,l⟩ := thread_leg Z baseLine low hi
  obtain_dep ⟨I,u⟩ := thread_leg Z line high hi
  have pass := thread_rates Z hw line baseLine maps tops issued crown proj steps cont high low limitMap lim hc unit
    enum onto hi a l u
  have ph := thread_map_projection Z line baseLine high.1 low.1 high.2.1 low.2.1 maps proj limitMap
  exact fa_upward Z hw low.2.2 high.2.2 ph hc unit enum onto (pass.2 fa)
    (directed_limit Z hw baseLine low dir hc)

theoremₛ open_part_probability (oc : Cond_order_d M C S C) (stage : OpenPart_d pairs C S A R z U T F)
    (price : OrderPrice_d pairs w C S) : ∃ g, Probability_d pairs w A R z g := by
  obtain_dep ⟨_,_,_,_,reg,alg,pf⟩ := price
  obtain_dep ⟨_,rate,_⟩ := condition_rates Z oc reg alg pf
  obtain_dep ⟨g,pg,_⟩ := rate_on_opens Z stage.1 stage.2.1 rate
  exact ⟨g,pg⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
