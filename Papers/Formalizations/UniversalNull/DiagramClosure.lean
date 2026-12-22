import Formalizations.UniversalNull.DiagramTowers

/-! Pass from continuous chains of coherently chosen arrows to the indexed preparation order and its closed auxiliary towers. -/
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
open YesMetaZFC.SetTheory.Combinatorics
variable {θ θ₀ θ₁ Δ : M.Domain}
variable (reg : M.IsRegularCardinal pairs k) (ak : M.mem a k)
open Insertion
variable {i₀ i₁ i₂ Γ Θ Φ Ψ Ω Λ : M.Domain}

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate ArrowSystem_d / arrowSystem_m (k I D E C) in M using I₀ :=
  ⟪(∀ f ∈ D, Formula.satisfies_isRelation_iff(f)) ∧
    (∀ i j f, diagramMap_sat_l(E,i,j,f) → i ∈ I ∧ j ∈ I ∧ f ∈ D) ∧
    (∀ i ∈ I, ∃ f, diagramMap_sat_l(E,i,i,f)) ∧
    (∀ i j l f g, diagramMap_sat_l(E,i,j,f) → diagramMap_sat_l(E,j,l,g) →
      ∃ h, diagramMap_sat_l(E,i,l,h) ∧ composite_sat_l(f,g,h)) ∧
    ∀ θ ∈ k, ∀ s, Formula.satisfies_isLimitOrdinal_iff(θ) → diagramRun_sat_l(I,D,E,C,θ,s) →
      ∃ x, diagramCone_sat_l(I,D,E,C,θ,s,x)⟫

set_predicate ArrowForcing_d / arrowForcing_m (a I E Δ) in M using I₀ :=
  ⟪(∀ j i, entry_sat_l(j,i,Δ) ↔ j ∈ I ∧ i ∈ I ∧ ∃ f, diagramMap_sat_l(E,i,j,f)) ∧
    cond_order_sat_l(I,Δ,I) ∧ towersOn_sat_l(a,I,Δ)⟫

set_predicate DiagramClosure_d / diagramClosure_m () bound in M using I₀ :=
  ⟪∀ a k I D E C, Formula.satisfies_isRegularCardinal_iff(k) → a ∈ k →
    ArrowSystem_d(k,I,D,E,C) → ∃ Δ, ArrowForcing_d(a,I,E,Δ)⟫
end

include reg ak in
theoremₛ arrow_forcing (sys : ArrowSystem_d pairs k I D E C) :
    ∃ Δ, ArrowForcing_d pairs a I E Δ := by
  obtain_dep ⟨graph,bound,unit,comp,lim⟩ := sys
  obtainₛ Δ,_gr,ord := ⟪j,i ∈ I | ∃ f, diagramMap_sat_l(E,i,j,f)⟫ using pairs
  have self i (hi : M.mem i I) := (ord i i).mpr ⟨hi,hi,unit i hi⟩
  have edge i j f (a : DiagramMap_d M E i j f) : M.mem f D ∧ ent j i Δ := by
    obtain ⟨hi,hj,hf⟩ := bound _ _ _ a
    exact ⟨hf,(ord _ _).mpr ⟨hj,hi,f,a⟩⟩
  refine ⟨Δ,ord,⟨self,?_,fun _ _ bad => (KP.mem_irrefl_d kp I ((ord _ _).mp bad).2.1).elim⟩,
    diagram_towers Z reg ak graph edge comp self
      (fun _ _ _ _ h => ((ord _ _).mp h).2.2) (fun θ s hθ => lim θ hθ s)⟩
  intro i j l _ _ _ ij jl
  obtain_dep ⟨f,a⟩ := ((ord _ _).mp jl).2.2
  obtain_dep ⟨g,b⟩ := ((ord _ _).mp ij).2.2
  obtain_dep ⟨h,c,_⟩ := comp _ _ _ _ _ a b
  exact (edge _ _ _ c).2

def diagramClosure : Sentence := ⟨diagramClosure_m,diagramClosure_m_freeClosed⟩

theoremₛ derives_diagramClosure : Derives ZFC diagramClosure := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (diagramClosure_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))) z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
    fun _ _ _ _ _ _ rk lt sys => arrow_forcing z rk lt sys

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
