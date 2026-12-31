import Formalizations.UniversalNull.PackedRigidity
import Formalizations.UniversalNull.BlockRectangle

/-! Local density in the packed algebra itself. The action in the fixedness test exists and is unique on every event. -/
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
variable (present : InputPresentation_d pairs w P z B R b D V Φ Ψ)
    (moves : MovesBase_d M Γ Φ r Γ') (tapes : TapeMoves_d pairs w P Ω Ω₀ Ψ r Γ')
    (target : LabelAction_d pairs F₀ Y' L' G' Γ') (subΩ : M.MemberSubset Ω w)
    (gen : TapeGenerated_d pairs w P Ω Ω₀ D V z Φ Ψ)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate PackedLocal_d / packedLocal_m (w P F₀ z B R Γ Ω Ω₀ D V I Φ Ψ) in M using Λ :=
  ⟪(∀ σ γ, entry_sat_l(σ,γ,Γ) → ∃ α, BooleanZF.cbh_sat_l(D,V,z,D,V,z,α) ∧
    Formula.satisfies_isBijectionFromTo_iff(α,D,D) ∧ packedMove_sat_l(w,P,Ω,Ω₀,Φ,Ψ,σ,γ,α) ∧
    ∀ β, BooleanZF.cbh_sat_l(D,V,z,D,V,z,β) → packedMove_sat_l(w,P,Ω,Ω₀,Φ,Ψ,σ,γ,β) →
      Formula.satisfies_extensionalEq_iff_eq(α,β)) ∧
    ∀ p ∈ I, packedFixed_sat_l(w,P,Ω,Ω₀,D,V,z,Φ,Ψ,Γ,p) →
      (∀ Ξ, denseBases_sat_l(w,P,F₀,z,B,R,Γ,Ξ) →
        ∃ θ ∈ Ξ, ∃ x ∈ I, entry_sat_l(x,p,V) ∧ inLift_sat_l(D,V,z,Φ,Ψ,θ,x)) ∧
      ∀ θ W Θ, productBases_sat_l(w,P,F₀,z,B,R,Γ,θ,W,Θ) →
        liftRectangle_sat_l(D,V,z,I,Φ,Ψ,θ,Θ,p)⟫

include hw py cart fam sub base fix algD pos dst pp iso bij cover present moves tapes target subΩ gen in
theoremₛ packed_local : PackedLocal_d pairs w P F₀ z B R Γ Ω Ω₀ D V I Φ Ψ := by
  have unique σ γ (sg : ent σ γ Γ) f g (hf : Cbh_d pairs D V z D V z f)
      (hg : Cbh_d pairs D V z D V z g) :=
    rigid_move Z hw py cart fam sub base fix algD present subΩ gen sg hf hg
  constructor
  · intro σ γ sg
    obtain_dep ⟨τ,_,st⟩ := target.1.2.2 _ (base.2.2.1.1.input_mem_of_pairMember sg)
    obtain_dep ⟨α,hom,ba,move,_⟩ := packed_motion Z algD dst iso bij present moves tapes target sg st
    exact ⟨α,hom,ba,move,fun β hb => unique _ _ sg _ _ hom hb move⟩
  intro p hp fixed
  obtain_dep ⟨y,_,py'⟩ := iso.function.2.2 _ ((pos.1 _).mp hp).1
  have stay σ τ (st : ent σ τ Γ') : ent y y τ := by
    obtain_dep ⟨γ,_,sg⟩ := base.2.2.1.1.2.2 _ (target.1.input_mem_of_pairMember st)
    obtain_dep ⟨α,hom,_,move,equ⟩ := packed_motion Z algD dst iso bij present moves tapes target sg st
    obtain_dep ⟨β,hb,mb,pp'⟩ := fixed _ _ sg
    exact equ _ _ _ _ (unique _ _ sg _ _ hb hom mb move ▸ pp') py' py'
  exact ⟨fun _ => packed_dense Z algD pos dst pp iso bij cover hp py' stay,
    fun _ _ _ => block_rectangle Z algD pos dst pp iso bij cover hp py' stay⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
