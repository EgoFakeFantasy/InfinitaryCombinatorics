import Formalizations.UniversalNull.PlacedTemplate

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

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate SerialAt_d / serialAt_m (c u Λ i x) in M using I₀ :=
  ⟪∃ d X θ r E v h W, placed_sat_l(c,u,Λ,i,d,X,θ,r,E,v,h,W) ∧ x ∈ E⟫

set_predicate OrderOfLayout_d / orderOfLayout_m (c u Λ i v) in M using I₀ :=
  ⟪∃ d X θ r E h W, placed_sat_l(c,u,Λ,i,d,X,θ,r,E,v,h,W)⟫
end

include idx col oc in
theoremₛ layout_orders (a : M.Domain) :
    ∃ J O U, fn O I U ∧ ∀ i d X θ r E v h W, Placed_d pairs c u Λ i d X θ r E v h W →
      ent i v O ∧ ∀ x, ent i x J ↔ M.mem x a ∧ M.mem x E := by
  obtainₛ S,sum := ⟪I ∪ a⟫
  obtainₛ J,_gr,points := ⟪i,x ∈ S | i ∈ I ∧ x ∈ a ∧ serialAt_sat_l(c,u,Λ,i,x)⟫ using pairs
  have total i (hi : M.mem i I) : ∃ v, OrderOfLayout_d pairs c u Λ i v := by
    obtain_dep ⟨d,X,θ,r,E,v,h,W,p⟩ := (idx i).mp hi
    exact ⟨v,d,X,θ,r,E,h,W,p⟩
  have uniq i (_hi : M.mem i I) v y (a : OrderOfLayout_d pairs c u Λ i v)
      (b : OrderOfLayout_d pairs c u Λ i y) : v = y := by
    obtain_dep ⟨_,_,_,_,_,_,_,p⟩ := a
    obtain_dep ⟨_,_,_,_,_,_,_,p'⟩ := b
    exact (placed_unique Z oc col p p').2.2.2.2.2.1
  obtainₛ U,ran := ⟪i ∈ I ↦ v | orderOfLayout_sat_l(c,u,Λ,i,v)⟫
  obtainₛ O,fo,law := ⟪i ∈ I ↦ v ∈ U | orderOfLayout_sat_l(c,u,Λ,i,v)⟫ using pairs
  case bound => exact fun i v hi p => (ran _).mpr ⟨i,hi,p⟩
  refine ⟨J,O,U,fo,?_⟩
  intro i d X θ r E v h W p
  have hi := (idx _).mpr ⟨d,X,θ,r,E,v,h,W,p⟩
  refine ⟨(law _ _).mpr ⟨hi,d,X,θ,r,E,h,W,p⟩,?_⟩
  intro x
  refine (points _ _).trans ⟨?_,fun hx => ⟨(sum _).mpr (.inl hi),(sum _).mpr (.inr hx.1),
    hi,hx.1,d,X,θ,r,E,v,h,W,p,hx.2⟩⟩
  rintro ⟨_,_,_,ha,_,_,_,_,_,_,_,_,p',hx⟩
  exact ⟨ha,(placed_unique Z oc col p' p).2.2.2.2.1 ▸ hx⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
