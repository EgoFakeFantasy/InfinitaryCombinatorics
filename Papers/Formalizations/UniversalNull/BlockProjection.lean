import Formalizations.UniversalNull.FinitePacking

/-! Reflect order and earlier ranges back to the original random presentation by the complete isomorphism. -/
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
variable (algD : Cba_d pairs D V z) (pos : PositivePart_d M D V z I J)
    (dst : Cba_d pairs Y' L' z) (pp : PositivePart_d M Y' L' z B' R')
    (iso : Cbh_d pairs D V z Y' L' z r) (bij : M.IsSetBijectionFromTo pairs r D Y')
    (ps : ProjectSection_d pairs B' R' B₀ R₀ π Δ)
    (cap : KeyBlock_d M w P X U F₀ Ω Γ' B' Δ)
    (cover : BlockCover_d pairs w P X U F₀ Ω z B R Γ Φ Ψ r Y' L' B' R' Γ')

include algD dst iso bij in
theoremₛ trace_lift (tr : TracesRange_d pairs Y' L' z Φ Ψ r θ Θ Δ)
    (av : ent a v Θ) (vy : ent v y Δ) (xy : ent x y r) :
    InLift_d pairs D V z Φ Ψ θ x := by
  obtain_dep ⟨s,hom,_,rev⟩ := inverse_complete Z algD dst iso bij
  intro N old cols cells
  obtain_dep ⟨Q,closed,read⟩ := complete_preimage Z hom old
  refine (read _ _ ((rev _ _).mpr xy)).mp (tr Q closed ⟨?_,?_⟩ a v y av vy)
  · exact fun b p u t bp pu ut => (read _ _ ((rev _ _).mpr ut)).mpr (cols _ _ _ bp pu)
  exact fun U u t uu ut => (read _ _ ((rev _ _).mpr ut)).mpr (cells _ _ uu)

include pos pp iso bij in
theoremₛ copy_positive (xy : ent x y r) : M.mem x I ↔ M.mem y B' := by
  rw [pos.1,pp.1]
  exact ⟨fun hx => ⟨iso.function.output_mem_of_pairMember xy,
    fun eq => hx.2 (bij.1.2 _ _ _ (eq ▸ xy) iso.zero)⟩,
    fun hy => ⟨iso.function.input_mem_of_pairMember xy,
    fun eq => hy.2 (iso.function.1.2 _ _ _ (eq ▸ xy) iso.zero)⟩⟩

include pos pp iso bij cap in
theoremₛ block_point (hp : M.mem p I) (py' : ent p y r)
    (fixed : ∀ σ τ, ent σ τ Γ' → ent y y τ) : ∃ a, ent a y Δ := by
  obtain_dep ⟨_,_,_,_,capture⟩ := cap
  exact (capture _).mpr ⟨(copy_positive Z pos pp iso bij py').mp hp,
    fun σ _ τ st => fixed σ τ st⟩

include pos pp iso bij ps in
theoremₛ block_representative (hx : M.mem x B₀) :
    ∃ y u, ent x y Δ ∧ M.mem u I ∧ ent u y r := by
  obtain_dep ⟨y,hy,xy⟩ := ps.2.1.2.2 _ hx
  obtain_dep ⟨u,_,uy⟩ := bij.2 _ ((pp.1 _).mp hy).1
  exact ⟨y,u,xy,(copy_positive Z pos pp iso bij uy).mpr hy,uy⟩

include algD dst pp iso bij ps in
theoremₛ represent_le (au : ent a u Δ) (bv : ent b v Δ) (xu : ent x u r) (yv : ent y v r) :
    ent a b R₀ ↔ ent x y V := by
  have hu := ps.2.1.output_mem_of_pairMember au
  have hv := ps.2.1.output_mem_of_pairMember bv
  exact (ps.2.2.2 _ _ _ _ (ps.2.2.1 _ _ au) bv).symm.trans
    ((show ent u v R' ↔ ent u v L' from
      ⟨fun h => ((pp.2 _ _).mp h).2.2,fun h => (pp.2 _ _).mpr ⟨hu,hv,h⟩⟩).trans
      (embedding_le Z algD dst iso bij.1.2 xu yv).symm)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
