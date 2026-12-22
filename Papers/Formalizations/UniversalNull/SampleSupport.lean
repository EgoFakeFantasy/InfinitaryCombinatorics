import Formalizations.UniversalNull.LabelOverlap
import Formalizations.UniversalNull.LiftProbability

/-! The old mark, the sampled petal and a clopen input are three Boolean values. A nonzero intersection descends through any complete Boolean homomorphism by the adjoint. -/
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

section
variable (M : Structure.{u})

set_predicate CellWitness_d / cellWitness_m (P μ s R e J m a r q) in M :=
  ⟪∃ b ∈ P, CantorMass.agree_sat_l(m,a,b) ∧ ∃ h ∈ s, entry_sat_l(h,q,R) ∧
    ∃ z ∈ e, entry_sat_l(z,r,J) ∧ atLabel_sat_l(μ,b,h,z)⟫

set_predicate Carries_d / carries_m (α β F) in M :=
  ⟪∀ i y, entry_sat_l(i,y,β) → ∃ x, entry_sat_l(i,x,α) ∧ entry_sat_l(x,y,F)⟫
end

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate SampleSupport_d / sampleSupport_m (w P μ s R e J k A V z Φ Ψ Λ) in M using I₀ :=
  ⟪∀ m ∈ w, ∀ a ∈ P, ∀ r ∈ e, ∀ q ∈ s, ∀ U, Prefix.keyTube_sat_l(w,P,k,m,a,U) →
    ∀ X Y W, entry_sat_l(r,X,Φ) → entry_sat_l(q,Y,Ψ) → entry_sat_l(U,W,Λ) →
      ∀ l ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(l,z) → entry_sat_l(l,X,V) →
        entry_sat_l(l,Y,V) → entry_sat_l(l,W,V) → cellWitness_sat_l(P,μ,s,R,e,J,m,a,r,q)⟫

theoremₛ move_support (alg : BooleanZF.Cba_d pairs A V z)
    (big : BooleanZF.Boolean_d pairs B T o) (hom : BooleanZF.Cbh_d pairs A V z B T o F)
    (support : SampleSupport_d pairs w P μ s R e J k A V z Φ Ψ Λ)
    (left : Carries_d M Φ Φ' F) (right : Carries_d M Ψ Ψ' F) (input : Carries_d M Λ Λ' F) :
    SampleSupport_d pairs w P μ s R e J k B T o Φ' Ψ' Λ' := by
  intro m hm a ha r hr q hq U tube X Y W rx qy uw l hl nz lx ly lw
  obtain_dep ⟨x,ex,xx⟩ := left r X rx
  obtain_dep ⟨y,ey,yy⟩ := right q Y qy
  obtain_dep ⟨v,ev,vw⟩ := input U W uw
  obtain_dep ⟨u,adj⟩ := BooleanZF.Cbh_d.adjoint_value_l pairs zf hom alg big hl
  have ne : u ≠ z := by
    intro h
    have lo := (adj.2.2 _ _ hom.zero).mpr (by rw [h]; exact alg.order.refl _ alg.bot_mem)
    exact nz (big.order.antisymm _ _ hl big.bot_mem lo (big.bot_le _ hl))
  exact support m hm a ha r hr q hq U tube x y v ex ey ev u adj.2.1 ne
    ((adj.2.2 _ _ xx).mp lx) ((adj.2.2 _ _ yy).mp ly) ((adj.2.2 _ _ vw).mp lw)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
