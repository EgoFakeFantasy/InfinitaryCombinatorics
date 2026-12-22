import Formalizations.UniversalNull.SpatialInputs
import Formalizations.UniversalNull.KeyFactors

/-! Restriction to any subgroup containing the local motions preserves compression, early sections and the specified rectangular factors. -/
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
open Prefix Forest Insertion
open Support
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
variable {Γ Δ Φ Ψ π Γ₁ Γ₂ Δ₁ Δ₂ G₁ G₂ Q₁ Q₂ : M.Domain}
    {f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : M.Domain}
variable {F₀ B₀ R₀ I₀ J₀ Φ₀ Ψ₀ Γ₀ G₀ : M.Domain}
variable (grp : AutGroup_d M X R F₀) (sub : M.MemberSubset F₀ F)
    (rep : LabelAction_d pairs F₀ Y T G Γ) (alg : BooleanZF.Cba_d pairs Y T o)
open RandomInput BooleanZF
variable {Γ₃ G₃ B₂ R₂ b₂ G₄ Γ₄ S₁ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (base : CompressedBase_d pairs w P F₀ Y L z B R b G Γ)
    (input : KeyInput_d pairs w P F₀ Y L z B R b Γ i D V I J Ψ Φ Γ₁ Q B₀ R₀ b₀ Γ₂)
variable {Y' L' B' R' b' G' Γ' D' V' I' J' Ψ' Φ' Γ₁' Q' B₀' R₀' b₀' Γ₂' H' : M.Domain}
    (base' : CompressedBase_d pairs w P F₀ Y' L' z B' R' b' G' Γ')
    (input' : KeyInput_d pairs w P F₀ Y' L' z B' R' b' Γ' i D' V' I' J' Ψ' Φ' Γ₁' Q' B₀' R₀' b₀' Γ₂')
    (path : InputPath_d pairs D V z Φ Ψ D' V' z Φ' Ψ' Δ g)
variable (grpX : AutGroup_d M X U F₀)
    (sm : PositivePart_d M Q V z B₀ R₀) (sm' : PositivePart_d M Q' V' z B₀' R₀')
open Compression
variable (ff : fn Δ B B') (equ : LabelMap_d M Γ₁ Γ₁' g)
    (inj : ∀ x y t, ent x t g → ent y t g → x = y)
    (rule : ∀ x y, ent x y f ↔ M.mem x B₀ ∧ ent x y g)
variable {Ξ Ξ₁ Ξ₂ Λ Θ Ω : M.Domain}
    (fix : ∀ σ, M.mem σ F₀ → FixesKeys_d M σ) (hi : M.mem i w)
    (next : CompressedBase_d pairs w P F₀ Q V z B₀ R₀ b₀ G₂ Γ₂)
variable (incl : M.MemberSubset H F₀)
    (localIncl : ∀ σ, M.mem σ F₀ → ∀ i, LocalOnly_d M w P i σ → M.mem σ H)
    (restricted : ∀ σ τ, ent σ τ Γ₀ ↔ M.mem σ H ∧ ent σ τ Γ)

include base incl localIncl in
theoremₛ subgroup_base :
    ∃ G₁ Γ₁, CompressedBase_d pairs w P H Y L z B R b G₁ Γ₁ ∧
      ∀ σ τ, ent σ τ Γ₁ ↔ M.mem σ H ∧ ent σ τ Γ := by
  obtain_dep ⟨alg,pos,act,K,H',A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ,I,J,stage,part,comp⟩ := base
  obtain_dep ⟨G₁,Γ₁,res,read⟩ := sub_labels Z act incl
  refine ⟨G₁,Γ₁,⟨alg,pos,res,K,H',A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ,I,J,stage,part,?_⟩,read⟩
  intro q hq i hi U cu ne d hd
  obtain_dep ⟨m,hm,L,O,o,e,Δ,sm,lay,grid,kept,supp,hits⟩ := comp q hq i hi U cu ne d hd
  refine ⟨m,hm,L,O,o,e,Δ,sm,lay,grid,kept,?_,hits⟩
  intro σ τ st
  obtain ⟨edge,s⟩ := supp _ _ st
  exact ⟨(read _ _).mpr ⟨localIncl σ (act.1.input_mem_of_pairMember edge) i
    (supported_local s),edge⟩,s⟩

include incl localIncl restricted in
theoremₛ subgroup_earlier (old : EarlierBase_d pairs w P F₀ z B R Γ Δ) :
    EarlierBase_d pairs w P H z B R Γ₀ Δ := by
  obtain_dep ⟨Y',L',T,S,b',G',Γ',π,data,ps,eq⟩ := old
  obtain_dep ⟨G₁,Γ₁,res,read⟩ := subgroup_base Z data incl localIncl
  exact ⟨Y',L',T,S,b',G₁,Γ₁,π,res,ps,fun σ γ τ sg st =>
    eq _ _ _ ((read _ _).mp sg).2 ((restricted _ _).mp st).2⟩

include incl localIncl restricted in
theoremₛ subgroup_dense (dense : DenseBases_d pairs w P F₀ z B R Γ Ξ) :
    DenseBases_d pairs w P H z B R Γ₀ Ξ :=
  ⟨dense.1,fun _ h => subgroup_earlier Z incl localIncl restricted (dense.2.1 _ h),dense.2.2⟩

include incl localIncl restricted in
theoremₛ subgroup_product (legs : ProductBases_d pairs w P F₀ z B R Γ Δ W Θ) :
    ProductBases_d pairs w P H z B R Γ₀ Δ W Θ :=
  ⟨subgroup_earlier Z incl localIncl restricted legs.1,
    ⟨legs.2.1.1,fun _ _ js _ _ st => legs.2.1.2 _ _ js _ _ ((restricted _ _).mp st).2⟩,
    legs.2.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
