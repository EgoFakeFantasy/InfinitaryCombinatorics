import Formalizations.UniversalNull.TerminalChain
import Formalizations.UniversalNull.ThreadMap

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
    (atLeg : ∀ i L I, PriceLeg_d M J i L I → ThreadLeg_d pairs θ B G Y i L ∧ ThreadLeg_d pairs θ E A X i I)

include line baseLine crown proj high low limitMap atLeg in
theoremₛ thread_face (hi : M.mem i θ) (a : StackEntry_d M E B F H i D V b C S f)
    (li : PriceLeg_d M J i L I) : LimitFace_d pairs D V b C S f Y T X R h L I := by
  obtain_dep ⟨od,hb,top,pr,oc⟩ := stack_vertex Z line baseLine crown proj hi a
  obtain_dep ⟨le,up⟩ := atLeg _ _ _ li
  refine ⟨od,oc,pr,hb,top,leg_section Z baseLine low hi a.1 le,
    leg_section Z line high hi a.2.2.1 up,?_⟩
  intro p x r s px pr' xs
  exact (le.2 _ _).mpr ⟨⟨D,V,a.1,pr.1.output_mem_of_pairMember pr'⟩,
    limitMap.2 _ hi _ _ _ _ _ a.2.2.2 pr' xs ((up.2 _ _).mp px).2⟩

include line baseLine atLeg in
theoremₛ thread_paths (hj : M.mem j θ) (ij : M.mem i j) (a : StackLink_d M A G i j L I)
    (d : PriceLeg_d M J j O N) (v : PriceLeg_d M J i W K) : Composite_d M L O W ∧ Composite_d M I N K := by
  obtain_dep ⟨⟨_,l⟩,_,u⟩ := a
  obtain_dep ⟨l',u'⟩ := atLeg _ _ _ d
  obtain_dep ⟨l'',u''⟩ := atLeg _ _ _ v
  exact ⟨leg_composite Z baseLine hj ij l l' l'',leg_composite Z line hj ij u u' u''⟩

include line foot high atLeg in
theoremₛ thread_cover (hy : M.mem y X) :
    ∃ x, M.mem x X ∧ ∃ i, M.mem i θ ∧ ∃ L I p, PriceLeg_d M J i L I ∧ ent p x I ∧ ent x y R := by
  obtain_dep ⟨i,hi,K,p,a,py⟩ := leg_covers Z line high hy
  obtain_dep ⟨L,I,v⟩ := foot _ hi
  obtain rfl := same_leg Z a (atLeg _ _ _ v).2
  exact ⟨y,hy,i,hi,L,K,p,v,py,high.2.2.refl _ hy⟩

variable (lim : ∀ j, M.mem j θ → ∃ i, M.mem i θ ∧ M.mem j i)
    (hc : M.mem c Y) (unit : ∀ p, M.mem p Y → ent p c T)

include hw line baseLine maps tops issued crown proj steps cont high low limitMap lim hc unit in
theoremₛ thread_rates (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hi : M.mem i θ) (a : StackEntry_d M E B F H i D V b C S f)
    (l : ThreadLeg_d pairs θ B G Y i L) (u : ThreadLeg_d pairs θ E A X i I) :
    StateSquare_d M w D V b C S f Y T c X R h L I ∧ (Fa_d pairs w D V b C S f → Fa_d pairs w Y T c X R h) := by
  obtain_dep ⟨J,legs,foot,atLeg⟩ := thread_legs Z line baseLine high low
  obtain_dep ⟨_,_,v⟩ := foot _ hi
  obtain rfl := same_leg Z l (atLeg _ _ _ v).1
  obtain rfl := same_leg Z u (atLeg _ _ _ v).2
  have ph := thread_map_projection Z line baseLine high.1 low.1 high.2.1 low.2.1 maps proj limitMap
  refine terminal_squares Z hw line baseLine maps tops issued legs foot crown proj steps cont lim
    ⟨low.2.2,hc,unit,ph,high.2.2⟩ ?_ ?_ ?_ enum onto hi a v
  · intro i hi D V b C S f L I a li
    exact thread_face Z line baseLine crown proj high low limitMap atLeg hi a li
  · intro j hj i ij L I O N W K a d t
    exact thread_paths Z line baseLine atLeg hj ij a d t
  exact fun y hy => thread_cover Z line foot high atLeg hy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
