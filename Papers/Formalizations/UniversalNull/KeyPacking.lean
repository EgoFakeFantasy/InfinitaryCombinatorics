import Formalizations.UniversalNull.TapeExtension
import Formalizations.UniversalNull.BlockStart
import Formalizations.UniversalNull.KeyRaw

/-! A packed presentation records the full action, its compressed fixed subalgebra and how the original family of sections or a fixed factor sits in it. -/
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
variable {r' ι κ ζ θ θ' ℓ Λ₀ Λ₀' Γ₀' G₀' Θ₁ Λ₁ Ξ' : M.Domain}
variable {Ω₀ Ω₁ Ω₂ Ω₃ κ₀ κ₁ κ₂ κ₃ ρ₀ ρ₁ G₅ Γ₅ : M.Domain}

section
variable (Λ : kpair_convention_l.Interpretation M)

set_predicate InputPresentation_d / inputPresentation_m (w P z B R b D V Φ Ψ) in M using Λ :=
  ⟪∃ K H A T t W C S c f F E k, randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ)⟫

set_predicate BlockCover_d / blockCover_m
    (w P X U F₀ Ω z B R Γ Φ Ψ r Y' L' B' R' Γ') in M using Λ :=
  ⟪∃ Q V I J c G₂ Γ₂ π Δ, compressedBase_sat_l(w,P,F₀,Q,V,z,I,J,c,G₂,Γ₂) ∧
    projectSection_sat_l(B',R',I,J,π,Δ) ∧ labelMap_sat_l(Γ₂,Γ',Δ) ∧
    keyBlock_sat_l(w,P,X,U,F₀,Ω,Γ',B',Δ) ∧ tracedBases_sat_l(w,P,F₀,z,B,R,Γ,Φ,Ψ,r,Y',L',I,J,Γ₂,Δ)⟫

set_predicate KeyPacking_d / keyPacking_m (w P X U F₀ z B R b Γ Ω Ω₀) in M using Λ :=
  ⟪∃ D V Φ Ψ Y' L' B' R' b' G' Γ' r, inputPresentation_sat_l(w,P,z,B,R,b,D,V,Φ,Ψ) ∧
    compressedBase_sat_l(w,P,F₀,Y',L',z,B',R',b',G',Γ') ∧
    BooleanZF.cbh_sat_l(D,V,z,Y',L',z,r) ∧ Formula.satisfies_isBijectionFromTo_iff(r,D,Y') ∧
    movesBase_sat_l(Γ,Φ,r,Γ') ∧ tapeMoves_sat_l(w,P,Ω,Ω₀,Ψ,r,Γ') ∧
    blockCover_sat_l(w,P,X,U,F₀,Ω,z,B,R,Γ,Φ,Ψ,r,Y',L',B',R',Γ')⟫
end

include hw py cart fam sub onto base grpX fix hi in
theoremₛ packing_singleton (single : ∀ a, M.mem a Ω ↔ a = i)
    (keys : KeyTapes_d M w Ω Ω₀) :
    KeyPacking_d pairs w P X U F₀ z B R b Γ Ω Ω₀ := by
  obtain_dep ⟨D,V,I,J,Ψ,Φ,Γ₁,Q,B₀,R₀,b₀,G₂,Γ₂,input,small⟩ :=
    key_step Z enum onto w P X U F F₀ Y L z B R b G Γ hw py cart fam grpX sub fix base i hi
  obtain_dep ⟨c,G₁,raw⟩ := key_raw Z hw py enum onto base input hi
  obtain_dep ⟨r,p,Δ,iso,bij,unit,ps,equ,block,id⟩ :=
    first_block Z cart input grpX small single
  refine ⟨D,V,Φ,Ψ,D,V,I,J,c,G₁,Γ₁,r,?_,raw,iso,bij,
    initial_motion Z hw py enum onto base input unit,
    first_tapes Z hw py enum onto base input single keys unit,
    Q,V,B₀,R₀,b₀,G₂,Γ₂,p,Δ,small,ps,equ,block,
    first_traces Z hw py cart fam sub enum onto base input grpX fix hi small id unit⟩
  obtain_dep ⟨K,H,A,T,t,W,C,S,c,f,F,E,k,_,_,_,stage,_⟩ := input
  exact ⟨K,H,A,T,t,W,C,S,c,f,F,E,k,stage⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
