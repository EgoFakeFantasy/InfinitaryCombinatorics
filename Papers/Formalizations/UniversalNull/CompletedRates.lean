import Formalizations.UniversalNull.CompletedFaces
import Formalizations.UniversalNull.TerminalChain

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
variable {z₀ z₁ : M.Domain}
variable (high : ThreadLimit_d pairs θ E A X R) (low : ThreadLimit_d pairs θ B G Y T)
    (limitMap : ThreadMap_d pairs θ A G F X Y h)
    (up : OpenPart_d pairs X R K₀ V₀ z₀ X₀ R₀ Φ)
    (down : OpenPart_d pairs Y T K₁ V₁ z₁ Y₀ R₁ Ψ)
    (upper : ∀ i, M.mem i θ → ∀ D V, OrderAt_d M E i D V → BooleanStage_d pairs D V)
    (lower : ∀ i, M.mem i θ → ∀ D V, OrderAt_d M B i D V → BooleanStage_d pairs D V)
    (ph : Projection_d pairs X₀ R₀ Y₀ R₁ g) (onP : OnPrincipals_d M Φ Ψ h g)
    (barLeg : ∀ i L I, PriceLeg_d M J i L I →
      CompletedLeg_d pairs θ B G Y Y₀ Ψ i L ∧ CompletedLeg_d pairs θ E A X X₀ Φ i I)

variable (lim : ∀ j, M.mem j θ → ∃ i, M.mem i θ ∧ M.mem j i)

include hw line baseLine maps tops issued crown proj steps cont high low limitMap up down upper lower ph onP lim in
theoremₛ completed_rates (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hi : M.mem i θ) (a : StackEntry_d M E B F H i D V b C S f)
    (l : CompletedLeg_d pairs θ B G Y Y₀ Ψ i L) (u : CompletedLeg_d pairs θ E A X X₀ Φ i I) :
    StateSquare_d M w D V b C S f Y₀ R₁ Y X₀ R₀ g L I ∧ (Fa_d pairs w D V b C S f → Fa_d pairs w Y₀ R₁ Y X₀ R₀ g) := by
  obtain_dep ⟨J,legs,foot,barLeg⟩ := completed_legs Z line baseLine high low up down
  obtain_dep ⟨_,_,v⟩ := foot _ hi
  obtain rfl := same_completed_leg Z l (barLeg _ _ _ v).1
  obtain rfl := same_completed_leg Z u (barLeg _ _ _ v).2
  obtain_dep ⟨bY,unit⟩ := crown _ hi _ _ _ a.1 a.2.1
  obtain_dep ⟨c,hc,_⟩ := leg_top Z baseLine low hi a.1 bY unit
  obtain ⟨hy,top⟩ := open_part_top Z down hc
  refine terminal_squares Z hw line baseLine maps tops issued legs foot crown proj steps cont lim
    ⟨open_part_order Z down,hy,top,ph,open_part_order Z up⟩ ?_ ?_ ?_ enum onto hi a v
  · intro i hi D V b C S f L I a li
    exact completed_face Z line baseLine crown proj high low limitMap up down upper lower ph onP barLeg hi a li
  · intro j hj i ij L I O N W K a d t
    exact completed_paths Z line baseLine barLeg hj ij a d t
  exact fun y hy => completed_cover Z line foot high up barLeg hy

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate BooleanLine_d / booleanLine_m (θ E A) in M using I₀ :=
  ⟪orderChain_sat_l(θ,E,A) ∧ ∀ i ∈ θ, ∀ D V, orderAt_sat_l(E,i,D,V) → booleanStage_sat_l(D,V)⟫

set_predicate BooleanLimit_d / booleanLimit_m (θ E A X R K V z U T Φ) in M using I₀ :=
  ⟪threadLimit_sat_l(θ,E,A,X,R) ∧ openPart_sat_l(X,R,K,V,z,U,T,Φ) ∧
    cond_order_sat_l(U,T,U) ∧ (∀ i ∈ θ, ∀ D W, orderAt_sat_l(E,i,D,W) →
      ∃ f L, completedLeg_sat_l(θ,E,A,X,U,Φ,i,L) ∧ Insertion.projection_sat_l(U,T,D,W,f) ∧
        section_sat_l(U,T,D,W,f,L)) ∧
    (∀ j ∈ θ, ∀ i ∈ j, ∀ f L I J, priceLink_sat_l(A,i,j,f,L) → completedLeg_sat_l(θ,E,A,X,U,Φ,j,I) →
      completedLeg_sat_l(θ,E,A,X,U,Φ,i,J) → composite_sat_l(L,I,J)) ∧
    ∀ y ∈ U, ∃ i ∈ θ, ∃ L p x, completedLeg_sat_l(θ,E,A,X,U,Φ,i,L) ∧
      entry_sat_l(p,x,L) ∧ entry_sat_l(x,y,T)⟫
end

theoremₛ boolean_limit (old : BooleanLine_d pairs θ E A) :
    ∃ X R K V z U T Φ, BooleanLimit_d pairs θ E A X R K V z U T Φ := by
  obtain_dep ⟨line,upper⟩ := old
  obtain_dep ⟨X,R,lim⟩ := thread_limit Z line
  obtain_dep ⟨K,V,z,U,T,Φ,stage⟩ := open_part Z lim.2.2
  refine ⟨X,R,K,V,z,U,T,Φ,lim,stage,open_part_order Z stage,?_,?_,fun _ hy =>
    completed_leg_dense Z line lim stage hy⟩
  · intro i hi D W e
    obtain_dep ⟨L,l⟩ := completed_leg Z line lim stage hi
    obtain_dep ⟨f,a⟩ := completed_leg_section Z line lim stage upper hi e l
    exact ⟨f,L,l,a⟩
  intro j hj i ij f L I J a b' d
  exact completed_leg_path Z line hj ij a b' d

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
