import Formalizations.UniversalNull.SharedSerial
import Formalizations.UniversalNull.TagLift

/-! Placed copies either have a simultaneous extension by tags or have an initial petal mark above every common tag. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate Coalesces_d / coalesces_m (c u Ω Λ i j X Y E v h W r₀ r₁) in M using I₀ :=
  ⟪∃ b d U η r g Φ Ψ, placed_sat_l(c,u,Λ,b,d,U,η,r,E,v,g,W) ∧
    (∀ x, x ∈ U ↔ x ∈ X ∨ x ∈ Y) ∧ mergedTags_sat_l(E,h,r₀,r₁,r,g) ∧
    tagStep_sat_l(c,u,Ω,Λ,i,b) ∧ tagStep_sat_l(c,u,Ω,Λ,j,b) ∧
    liftsTop_sat_l(c,u,Λ,i,b,Φ) ∧ liftsTop_sat_l(c,u,Λ,j,b,Ψ)⟫

set_predicate PairReduction_d / pairReduction_m () bound in M using I₀ :=
  ⟪∀ w a k c u Ω Γ D Λ, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isCardinalSuccessor_iff(a,w) → Formula.satisfies_isCardinalSuccessor_iff(k,a) →
    Formula.satisfies_isCardinalSuccessor_iff(c,k) → (∀ x, ¬ x ∈ u) → h_sat_l(k,Γ) →
    diagrams_sat_l(w,a,k,u,Ω,Γ,D) → Formula.satisfies_isInjectionFromTo_iff(Λ,D,k) →
    ∀ δ ∈ c, ∀ q ∈ δ, ∀ i j d X Y θ r₀ r₁ E v h W B L,
      placed_sat_l(c,u,Λ,i,d,Y,θ,r₁,E,v,h,W) → placed_sat_l(c,u,Λ,j,d,X,θ,r₀,E,v,h,W) →
      X ⊆ δ → (∀ x, (x ∈ q ∧ x ∈ X) ↔ (x ∈ δ ∧ x ∈ Y)) →
      diagramBody_sat_l(Ω,W,E,v,B,L) →
      (Coalesces_d(c,u,Ω,Λ,i,j,X,Y,E,v,h,W,r₀,r₁) ∨
        ∃ m α β, firstPetal_sat_l(B,r₀,r₁,q,δ,m,α,β) ∧ sharedSerial_sat_l(E,h,r₀,r₁,m,L))⟫
end

theoremₛ pair_reduction : PairReduction_d pairs := by
  intro w a k c u Ω Γ D Λ hw sa sk sc empty layer family col δ dc q qd
    i j d X Y θ r₀ r₁ E v h W B L right left low cut body
  have ia : M.IsInfiniteCardinal pairs w a := ⟨sa.1,inc Z (sa.1.1.transitive.memberSubset sa.2.1)⟩
  have wk := sk.1.1.transitive _ sk.2.1 _ sa.2.1
  by_cases root : RootMarks_d M B r₀ q
  · obtain_dep ⟨b,d₀,U,η,r,g,ext,join,together,bi,bj⟩ :=
      union_index Z hw sc.1.1 sk col family layer ia empty left right qd dc low cut wk body root
    obtain_dep ⟨Φ,fi,_⟩ := lift_tags Z col family bi
    obtain_dep ⟨Ψ,fj,_⟩ := lift_tags Z col family bj
    exact .inl ⟨b,d₀,U,η,r,g,Φ,Ψ,ext,join,together,bi,bj,fi,fj⟩
  obtain_dep ⟨_,_,db⟩ := left.1
  obtain_dep ⟨_,good,B',L',body',fits⟩ :=
    decorated_template Z family (col.1.input_mem_of_pairMember db) left.2.2.2.1
  obtain ⟨rfl,rfl⟩ := body_unique body body'
  have lft := left.2.2.2.2
  have rgt := right.2.2.2.2
  obtain_dep ⟨m,α,β,first⟩ := first_petal Z sc.1.1 cut lft rgt low dc qd fits root
  exact .inr ⟨m,α,β,first,shared_serial Z sc.1.1 cut lft rgt low dc qd fits good first⟩

def pairReduction : Sentence := ⟨pairReduction_m,pairReduction_m_freeClosed⟩

theoremₛ derives_pairReduction : Derives ZFC pairReduction := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (pairReduction_sat_l (kpair_interpretation_l N z.1
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))) z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
      (pair_reduction z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
