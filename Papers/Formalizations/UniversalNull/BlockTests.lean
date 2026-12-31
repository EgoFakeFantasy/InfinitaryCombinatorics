import Formalizations.UniversalNull.BlockColumns
import Formalizations.UniversalNull.KeyDensity
import Formalizations.UniversalNull.KeyFactors

/-! Both density assertions are carried along one and the same embedding. They remain indexed by the original stages or factors. -/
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

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate TracedBases_d / tracedBases_m
    (w P F₀ z B₂ R₂ Γ₃ Λ₀ Ξ r Y' L' B R Γ Δ) in M using Λ :=
  ⟪(∀ U, denseBases_sat_l(w,P,F₀,z,B₂,R₂,Γ₃,U) →
    ∃ V, denseBases_sat_l(w,P,F₀,z,B,R,Γ,V) ∧ ∀ f ∈ V, ∃ θ ∈ U,
      tracesRange_sat_l(Y',L',z,Λ₀,Ξ,r,θ,f,Δ)) ∧
    ∀ θ W ρ, productBases_sat_l(w,P,F₀,z,B₂,R₂,Γ₃,θ,W,ρ) →
    ∃ f g, productBases_sat_l(w,P,F₀,z,B,R,Γ,f,W,g) ∧
      tracesRange_sat_l(Y',L',z,Λ₀,Ξ,r,θ,f,Δ) ∧ tracesSide_sat_l(Λ₀,r,ρ,g,Δ)⟫

include hw py cart fam sub onto base input path grpX fix hi next in
theoremₛ traced_step (append : AppendedColumns_d M Λ₀ Λ r j Ψ' r')
    (lift : ∀ x y, ent x y Φ' → ent x y j)
    (mono : ∀ x y, ent x y f → ent x y g)
    (toY : ∀ x y, ent x y r → M.mem y Y') (hom : Cbh_d pairs Y' L' z D' V' z j)
    (tr : TracedBases_d pairs w P F₀ z B₂ R₂ Γ₃ Λ₀ Λ r Y' L' B R Γ Δ) :
    TracedBases_d pairs w P F₀ z B₂ R₂ Γ₃ Λ₀ Λ r' D' V' B₀ R₀ Γ₂ f := by
  constructor
  · intro W dense
    obtain_dep ⟨U,early,ran⟩ := tr.1 W dense
    obtain_dep ⟨V,T,output,ft,all,law⟩ :=
      key_dense Z hw py cart fam sub enum onto base input grpX next.2.1 fix hi early
    refine ⟨V,output,?_⟩
    intro t ht
    obtain_dep ⟨a,at'⟩ := (all _).mp ht
    obtain_dep ⟨θ,hθ,mem⟩ := ran a (ft.input_mem_of_pairMember at')
    exact ⟨θ,hθ,trace_range_step Z path append lift mono toY hom mem (law _ _ at')⟩
  intro θ W ρ prod
  obtain_dep ⟨a,c,legs,mem,side⟩ := tr.2 θ W ρ prod
  obtain_dep ⟨e,t,output,rule,cells⟩ :=
    key_product Z hw py cart fam sub enum onto base input grpX fix hi next legs
  exact ⟨e,t,output,trace_range_step Z path append lift mono toY hom mem rule,
    trace_side_step Z path append lift mono side cells⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
