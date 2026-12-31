import Formalizations.UniversalNull.CompletedLeg
import Formalizations.UniversalNull.StackFaces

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

include line baseLine high low up down in
theoremₛ completed_legs :
    ∃ J, SingleRow_d M J ∧ (∀ i, M.mem i θ → ∃ L I, PriceLeg_d M J i L I) ∧
      ∀ i L I, PriceLeg_d M J i L I → CompletedLeg_d pairs θ B G Y Y₀ Ψ i L ∧ CompletedLeg_d pairs θ E A X X₀ Φ i I := by
  obtainₛ U,im,J,ff,read := ⟪i ∈ θ ↦ v | ∃ L I, completedLeg_sat_l(θ,B,G,Y,Y₀,Ψ,i,L) ∧
    completedLeg_sat_l(θ,E,A,X,X₀,Φ,i,I) ∧ kpair_sat_l(v,L,I)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨L,a⟩ := completed_leg Z baseLine low down hi
    obtain_dep ⟨I,b'⟩ := completed_leg Z line high up hi
    obtain_dep ⟨v,li⟩ := (pairs).total L I
    exact ⟨v,L,I,a,b',li⟩
  case unique =>
    rintro _ _ x y ⟨_,_,a,b',li⟩ ⟨_,_,d,e,kn⟩
    obtain rfl := same_completed_leg Z a d
    obtain rfl := same_completed_leg Z b' e
    exact kpair_unique_l M Z.1 li kn
  refine ⟨J,ff.1.2,?_,?_⟩
  · intro i hi
    obtain_dep ⟨v,_,iv⟩ := ff.2.2 _ hi
    obtain_dep ⟨_,L,I,_,_,li⟩ := (read _ _).mp iv
    exact ⟨L,I,v,iv,li⟩
  rintro i L I ⟨v,iv,li⟩
  obtain_dep ⟨_,_,_,a,b',kn⟩ := (read _ _).mp iv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M li kn
  exact ⟨a,b'⟩


include line baseLine crown proj high low limitMap up down upper lower ph onP barLeg in
theoremₛ completed_face (hi : M.mem i θ) (a : StackEntry_d M E B F H i D V b C S f)
    (li : PriceLeg_d M J i L I) : LimitFace_d pairs D V b C S f Y₀ R₁ X₀ R₀ g L I := by
  obtain_dep ⟨od,hb,top,pr,oc⟩ := stack_vertex Z line baseLine crown proj hi a
  obtain_dep ⟨l,u⟩ := barLeg _ _ _ li
  have first := completed_leg_section Z baseLine low down lower hi a.1 l
  have next := completed_leg_section Z line high up upper hi a.2.2.1 u
  refine ⟨od,oc,pr,hb,top,first,next,?_⟩
  obtain_dep ⟨M₀,_,_,l,_,_,lc⟩ := l
  obtain_dep ⟨M₁,_,_,u,_,_,uc⟩ := u
  obtain_dep ⟨_,_,s⟩ := leg_section Z line high hi a.2.2.1 u
  intro p x q y px pq xy
  obtain_dep ⟨r,pr',rx⟩ := (uc _ _).mp px
  obtain_dep ⟨t,ht,rt⟩ := limitMap.1.2.2 _ (s.1.output_mem_of_pairMember pr')
  obtain_dep ⟨v,_,tv⟩ := down.2.2.2.1.2.2 _ ht
  obtain rfl := ph.1.1.2 _ _ _ xy (onP _ _ _ _ rt rx tv)
  exact (lc _ _).mpr ⟨t,(l.2 _ _).mpr ⟨⟨D,V,a.1,pr.1.output_mem_of_pairMember pq⟩,
    limitMap.2 _ hi _ _ _ _ _ a.2.2.2 pq rt ((u.2 _ _).mp pr').2⟩,tv⟩

include line baseLine barLeg in
theoremₛ completed_paths (hj : M.mem j θ) (ij : M.mem i j) (a : StackLink_d M A G i j L I)
    (d : PriceLeg_d M J j O N) (v : PriceLeg_d M J i W K) : Composite_d M L O W ∧ Composite_d M I N K := by
  obtain_dep ⟨⟨_,l⟩,_,u⟩ := a
  obtain_dep ⟨l',u'⟩ := barLeg _ _ _ d
  obtain_dep ⟨l'',u''⟩ := barLeg _ _ _ v
  exact ⟨completed_leg_path Z baseLine hj ij l l' l'',completed_leg_path Z line hj ij u u' u''⟩

include line foot high up barLeg in
theoremₛ completed_cover (hy : M.mem y X₀) :
    ∃ x, M.mem x X₀ ∧ ∃ i, M.mem i θ ∧ ∃ L I p, PriceLeg_d M J i L I ∧ ent p x I ∧ ent x y R₀ := by
  obtain_dep ⟨i,hi,K,p,x,a,px,xy⟩ := completed_leg_dense Z line high up hy
  obtain_dep ⟨L,I,v⟩ := foot _ hi
  obtain rfl := same_completed_leg Z a (barLeg _ _ _ v).2
  exact ⟨x,((up.2.2.1.2 _ _).mp xy).1,i,hi,L,K,p,v,px,xy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
