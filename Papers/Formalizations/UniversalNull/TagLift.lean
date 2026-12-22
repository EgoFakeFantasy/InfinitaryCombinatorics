import Formalizations.UniversalNull.UnionIndex
import Formalizations.UniversalNull.LayoutLift

/-! A change of tags lifts through the identity on the original complete algebra. -/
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

variable (family : Diagrams_d pairs w a k u Ω Γ D)

include col family in
theoremₛ lift_tags (step : TagStep_d pairs c u Ω Λ i j) :
    ∃ Φ, LiftsTop_d pairs c u Λ i j Φ ∧ ∀ x y, ent x y Φ → x = y := by
  obtain_dep ⟨d,X,θ,r,E,v,h,W,e,Y,η,s,g,B,L,left,right,_,_,_,more⟩ := step
  obtain_dep ⟨_,_,_,_,_,A,T,z,f,σ,alg,num,_⟩ :=
    printed Z col (diagrams_printable Z family) left
  obtainₛ Φ,ff,law := ⟪x ∈ A ↦ y ∈ A | y = x⟫ using pairs
  have same x y (xy : ent x y Φ) := ((law _ _).mp xy).2.symm
  have bj : M.IsSetBijectionFromTo pairs Φ A A :=
    ⟨⟨ff,fun _ _ _ h g => (same _ _ h).trans (same _ _ g).symm⟩,
      fun x hx => ⟨x,hx,(law _ _).mpr ⟨hx,rfl⟩⟩⟩
  have hom := alg.order_iso_l pairs alg.toBoolean_d bj (by
    intro x y a b xa yb
    rw [same _ _ xa,same _ _ yb])
  refine ⟨Φ,⟨A,T,z,f,r,h,A,T,z,f,s,g,⟨alg,d,X,θ,E,v,W,left,num⟩,
    ⟨alg,e,Y,η,E,v,W,right,num⟩,hom,bj.1.2,?_⟩,same⟩
  rintro α x y ⟨p,n,px,pn,an⟩ xy
  obtain_dep ⟨l,pl,al⟩ := more p (num.1.1.input_mem_of_pairMember px) n α pn an
  exact ⟨p,l,same _ _ xy ▸ px,pl,al⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
