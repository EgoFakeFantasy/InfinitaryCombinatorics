import Formalizations.UniversalNull.StageIndex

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (inh : ∀ i, M.mem i I → ∃ x, M.mem x a ∧ ent i x J)
    (domain : ∀ p, M.mem p B ↔ ∃ i, M.mem i I ∧ ∃ x, M.mem x a ∧ ent i x J ∧ KPair_d M p i x)
variable (bij : M.IsSetBijectionFromTo pairs K I D)
    (hit : ∀ i d, ent i d K ↔ M.mem i I ∧ StageIndex_d M d B i)

include domain bij hit in
theoremₛ index_cover :
    (∀ d, M.mem d D → ∀ p, M.mem p d → M.mem p B) ∧
    (∀ p, M.mem p B → ∃ d, M.mem d D ∧ M.mem p d) ∧
    (∀ d e, M.mem d D → M.mem e D → ∀ p, M.mem p d → M.mem p e → d = e) := by
  refine ⟨?_,?_,?_⟩
  · intro d hd p hp
    obtain_dep ⟨i,_,id'⟩ := bij.2 _ hd
    exact ((((hit i d).mp id').2 p).mp hp).1
  · intro p hp
    obtain_dep ⟨i,hi,x,_,_,px⟩ := (domain _).mp hp
    obtain_dep ⟨d,hd,id'⟩ := bij.1.1.2.2 _ hi
    exact ⟨d,hd,(((hit _ _).mp id').2 p).mpr ⟨hp,x,px⟩⟩
  intro d e hd he p pd pe
  obtain_dep ⟨i,_,id'⟩ := bij.2 _ hd
  obtain_dep ⟨j,_,je⟩ := bij.2 _ he
  obtain rfl := stage_apart ((hit _ _).mp id').2 ((hit _ _).mp je).2 pd pe
  exact bij.1.1.1.2 _ _ _ id' je

include domain bij hit in
theoremₛ index_serial :
    ∃ F, fn F B a ∧ (∀ p x, ent p x F ↔ M.mem p B ∧ ∃ i, KPair_d M p i x) ∧
      ∀ d, M.mem d D → ∀ p q x, M.mem p d → M.mem q d → ent p x F → ent q x F → p = q := by
  obtainₛ F,ff,read := ⟪p ∈ B ↦ x ∈ a | ∃ i, kpair_sat_l(p,i,x)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨i,_,x,_,_,px⟩ := (domain _).mp hp
    exact ⟨x,i,px⟩
  case unique =>
    rintro p _ x y ⟨_,px⟩ ⟨_,py⟩
    exact (kpair_injective_l M px py).2
  case bound =>
    rintro p x hp ⟨_,px⟩
    obtain_dep ⟨_,_,_,hy,_,py⟩ := (domain _).mp hp
    exact (kpair_injective_l M py px).2 ▸ hy
  refine ⟨F,ff,read,?_⟩
  intro d hd p q x hp hq px qx
  obtain_dep ⟨i,_,id'⟩ := bij.2 _ hd
  obtain_dep ⟨_,_,pi'⟩ := (((hit _ _).mp id').2 p).mp hp
  obtain_dep ⟨_,_,qi⟩ := (((hit _ _).mp id').2 q).mp hq
  obtain_dep ⟨_,_,pt⟩ := (read _ _).mp px
  obtain_dep ⟨_,_,qt⟩ := (read _ _).mp qx
  obtain rfl := (kpair_injective_l M pi' pt).1
  obtain rfl := (kpair_injective_l M qi qt).1
  exact (pairs).unique pt qt

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
