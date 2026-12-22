import Formalizations.UniversalNull.KeyCollection
import Formalizations.UniversalNull.FixedMotion

/-! A dense family of equivariant complete embeddings supplies the early witnesses for compression, even before compression at the limit is known. -/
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

theoremₛ base_roof (data : CompressedBase_d pairs w P F₀ Y L z B R b G Γ) :
    M.mem b B ∧ ∀ p, M.mem p B → ent p b R := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,hb,top,_⟩,_⟩ := data
  exact ⟨hb,top⟩

include grpX base in
theoremₛ along_labels (large : Cba_d pairs Y' L' z) (pos : PositivePart_d M Y' L' z B' R')
    (up : LabelAction_d pairs F₀ Y' L' G' Γ')
    (hb : M.mem b' B') (top : ∀ p, M.mem p B' → ent p b' R')
    (eq : LabelMap_d M Γ Γ' Δ) (ff : fn Δ B B')
    (fix : s = b' ∨ M.mem s B' ∧ ∀ σ τ, ent σ τ Γ' → ent s s τ) :
    AlongLeg_d M B' R' b' B R b Δ Γ Γ' s := by
  obtain_dep ⟨_,act⟩ := label_fixed Z grpX base.2.2.1
  obtain_dep ⟨_,act'⟩ := label_fixed Z grpX up
  obtain ⟨hb₀,top₀⟩ := base_roof Z base
  intro σ γ sg
  obtain_dep ⟨τ,ht,st⟩ := up.1.2.2 _ (base.2.2.1.1.input_mem_of_pairMember sg)
  obtain_dep ⟨α,one⟩ := part_aut Z hb₀ top₀ base.1 base.2.1 act
    (base.2.2.1.1.output_mem_of_pairMember sg)
  obtain_dep ⟨β,two⟩ := part_aut Z hb top large pos act' ht
  refine ⟨τ,α,β,st,one,two,?_,?_⟩
  · exact fun _ _ _ _ pq px qy => (two.2.2 _ _).mpr ⟨ff.output_mem_of_pairMember px,
      eq _ _ _ sg st _ _ _ _ ((one.2.2 _ _).mp pq).2 px qy⟩
  rcases fix with rfl|⟨hs,h⟩
  · exact two.2.1
  exact (two.2.2 _ _).mpr ⟨hs,h _ _ st⟩

include grpX in
theoremₛ early_labels (alg : Cba_d pairs Y L z) (pos : PositivePart_d M Y L z B R)
    (up : LabelAction_d pairs F₀ Y L G Γ)
    (hb : M.mem b B) (top : ∀ p, M.mem p B → ent p b R)
    (dense : DenseBases_d pairs w P F₀ z B R Γ Ξ)
    (hp : M.mem p B) : EarlyCompression_d pairs w P B R b z Ξ Γ p := by
  obtain_dep ⟨Δ,hd,x,y,xy,yp⟩ := dense.2.2 _ hp
  obtain_dep ⟨Y₀,L₀,B₀,R₀,b₀,G₀,Γ₀,π,data,ps,eq⟩ := dense.2.1 _ hd
  have leg := along_labels Z data grpX alg pos up hb top eq ps.2.1 (Or.inl rfl)
  obtain_dep ⟨base,part,_,K,H,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ,I,J,stage,small,comp⟩ := data
  exact ⟨Δ,hd,B₀,R₀,b₀,K,H,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ,I,J,π,Γ₀,x,y,
    ⟨Y₀,L₀,z,base,part⟩,stage,small,ps,leg,xy,yp,comp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
