import Formalizations.UniversalNull.PriceTables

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

section
variable (M : Structure.{u})
set_predicate PriceLeg_d / priceLeg_m (J i L I) in M :=
  ⟪∃ u, entry_sat_l(i,u,J) ∧ kpair_sat_l(u,L,I)⟫
set_predicate EdgeKey_d / edgeKey_m (η x) in M :=
  ⟪∃ j ∈ η, ∃ i ∈ j, kpair_sat_l(x,i,j)⟫
set_predicate TerminalBond_d / terminalBond_m (θ A G J x y) in M :=
  ⟪∃ i j, kpair_sat_l(x,i,j) ∧
    ((j ∈ θ ∧ stackBond_sat_l(A,G,x,y)) ∨ (Formula.satisfies_extensionalEq_iff_eq(j,θ) ∧ entry_sat_l(i,y,J)))⟫
end

variable (legs : SingleRow_d M J)
    (foot : ∀ i, M.mem i θ → ∃ L I, PriceLeg_d M J i L I)

include legs in
theoremₛ same_price_leg (a : PriceLeg_d M J i L I) (b' : PriceLeg_d M J i K N) :
    L = K ∧ I = N := by
  obtain_dep ⟨_,ix,li⟩ := a
  obtain_dep ⟨_,iy,kn⟩ := b'
  obtain rfl := legs _ _ _ ix iy
  exact kpair_injective_l M li kn

include line baseLine legs in
theoremₛ terminal_bond_unique (a : TerminalBond_d M θ A G J x y)
    (b' : TerminalBond_d M θ A G J x z) : y = z := by
  obtain_dep ⟨_,_,ij,u⟩ := a
  obtain_dep ⟨_,_,ij',v⟩ := b'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ij ij'
  rcases u with ⟨hi,l⟩ | ⟨hi,l⟩ <;> rcases v with ⟨hj,r⟩ | ⟨hj,r⟩
  · exact stack_bond_unique Z line baseLine l r
  · exact (proper Z hi hj).elim
  · exact (proper Z hj hi).elim
  exact legs _ _ _ l r

include line baseLine legs foot in
theoremₛ terminal_links (suc : M.SuccessorOf η θ) :
    ∃ Γ, SingleRow_d M Γ ∧
      (∀ i, M.mem i θ → ∀ L I, PriceLeg_d M J i L I → PriceLink_d M Γ i θ L I) ∧
      ∀ j, M.mem j θ → ∀ i, M.mem i j → ∀ L I, StackLink_d M A G i j L I → PriceLink_d M Γ i j L I := by
  obtainₛ P,grid := ⟪η × η⟫ using pairs
  obtainₛ K,keys := ⟪x ∈ P | edgeKey_sat_l(η,x)⟫
  obtainₛ U,im,Γ,ff,read := ⟪x ∈ K ↦ y | terminalBond_sat_l(θ,A,G,J,x,y)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨_,j,hj,i,ij,key⟩ := (keys _).mp hx
    rcases succ_cases Z suc hj with lt | rfl
    · obtain_dep ⟨L,I,a⟩ := choose_link Z line baseLine lt ij
      obtain_dep ⟨y,li⟩ := (pairs).total L I
      exact ⟨y,i,j,key,.inl ⟨lt,i,j,L,I,key,a,li⟩⟩
    obtain_dep ⟨_,_,y,iy,_⟩ := foot _ ij
    exact ⟨y,i,j,key,.inr ⟨rfl,iy⟩⟩
  case unique => exact fun _ _ _ _ => terminal_bond_unique Z line baseLine legs
  have keymem {i j x} (hj : M.mem j η) (ij : M.mem i j) (key : KPair_d M x i j) : M.mem x K :=
    (keys _).mpr ⟨(grid _).mpr ⟨i,(KP.successor_isOrdinal kp line.1 suc).transitive _ hj _ ij,j,hj,key⟩,
      j,hj,i,ij,key⟩
  refine ⟨Γ,ff.1.2,?_,?_⟩
  · rintro i hi L I ⟨y,iy,li⟩
    obtain_dep ⟨x,key⟩ := (pairs).total i θ
    exact ⟨x,y,key,(read _ _).mpr ⟨keymem suc.predecessor_mem hi key,i,θ,key,.inr ⟨rfl,iy⟩⟩,li⟩
  intro j hj i ij L I a
  obtain_dep ⟨x,key⟩ := (pairs).total i j
  obtain_dep ⟨y,li⟩ := (pairs).total L I
  exact ⟨x,y,key,(read _ _).mpr ⟨keymem ((suc _).mpr (.inl hj)) ij key,i,j,key,
    .inl ⟨hj,i,j,L,I,key,a,li⟩⟩,li⟩

include line baseLine in
theoremₛ thread_legs (high : ThreadLimit_d pairs θ E A X R) (low : ThreadLimit_d pairs θ B G Y S) :
    ∃ J, SingleRow_d M J ∧ (∀ i, M.mem i θ → ∃ L I, PriceLeg_d M J i L I) ∧
      ∀ i L I, PriceLeg_d M J i L I → ThreadLeg_d pairs θ B G Y i L ∧ ThreadLeg_d pairs θ E A X i I := by
  obtainₛ U,im,J,ff,read := ⟪i ∈ θ ↦ v | ∃ L I, threadLeg_sat_l(θ,B,G,Y,i,L) ∧
    threadLeg_sat_l(θ,E,A,X,i,I) ∧ kpair_sat_l(v,L,I)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨L,a⟩ := thread_leg Z baseLine low hi
    obtain_dep ⟨I,b'⟩ := thread_leg Z line high hi
    obtain_dep ⟨v,li⟩ := (pairs).total L I
    exact ⟨v,L,I,a,b',li⟩
  case unique =>
    rintro _ _ x y ⟨_,_,a,b',li⟩ ⟨_,_,d,e,kn⟩
    obtain rfl := same_leg Z a d
    obtain rfl := same_leg Z b' e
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

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
