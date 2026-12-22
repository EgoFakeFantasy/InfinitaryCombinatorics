import Formalizations.UniversalNull.LayoutProperties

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

set_predicate RealizesTop_d / realizesTop_m (c u Λ i A T z f r h) in M using I₀ :=
  ⟪BooleanZF.cba_sat_l(A,T,z) ∧ ∃ d X θ E v W,
    placed_sat_l(c,u,Λ,i,d,X,θ,r,E,v,h,W) ∧ taggedTop_sat_l(E,v,A,T,z,f)⟫

set_predicate LiftsTop_d / liftsTop_m (c u Λ i j Φ) in M using I₀ :=
  ⟪∃ A T z f r h B S o g s l, RealizesTop_d(c,u,Λ,i,A,T,z,f,r,h) ∧
    RealizesTop_d(c,u,Λ,j,B,S,o,g,s,l) ∧ BooleanZF.cbh_sat_l(A,T,z,B,S,o,Φ) ∧
    (∀ x y t, entry_sat_l(x,t,Φ) → entry_sat_l(y,t,Φ) → Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    keepsTags_sat_l(r,h,f,s,l,g,Φ)⟫
end

variable (ready : ∀ d, M.mem d D → ∀ θ E v h W, Template_d M d θ E v h W →
      Printable_d pairs w a k θ E v h)
    (bk : LayoutBook_d pairs a c u Λ I J O H)

include col ready bk in
theoremₛ stage_of_lift (lift : LiftsTop_d pairs c u Λ i j Φ) : StageArrow_d pairs a J O H i j := by
  obtain_dep ⟨A,T,z,f,r,h,B,S,o,g,s,l,⟨alg,_,_,_,_,_,_,p,num⟩,
    ⟨alg',_,_,_,_,_,_,q,num'⟩,hom,inj,keep⟩ := lift
  exact placed_arrow Z bk p q alg num alg' num' (printed Z col ready p).2.1
    (printed Z col ready q).2.1 hom inj keep

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
