import Formalizations.UniversalNull.InputPath

/-! A commutative triangle of old sections gives a commutative triangle of complete maps on the full random stages. -/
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
open Forest Insertion Samples
open Samples.Pricing RandomInput
variable {Φ Ψ Λ Φ₁ Ψ₁ Λ₁ Δ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open BooleanZF
variable {Φ₂ Ψ₂ H₂ O₂ : M.Domain}

theoremₛ input_path_unique
    (gen : IdleGenerated_d pairs D U Φ H O z Ψ H)
    (last : RandomStage_d pairs w P E J c K₁ B₁ o A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁)
    (ff : fn L D E)
    (first : InputPath_d pairs H O z Φ Ψ H₁ O₁ o Φ₁ Ψ₁ L F)
    (second : InputPath_d pairs H O z Φ Ψ H₁ O₁ o Φ₁ Ψ₁ L G) : F = G := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_,_,cl,fr,_,_⟩ := last
  apply rigid_input Z gen alg first.1 second.1
  · intro i x ix y xy
    obtain_dep ⟨v,u,iv,vu,xu⟩ := first.2.1 i x ix
    obtain_dep ⟨r,t,ir,rt,xt⟩ := second.2.1 i x ix
    have e := ff.1.2 _ _ _ ir iv
    subst r
    have same := (fr.1.2 _ _ _ rt vu).trans (first.1.function.1.2 _ _ _ xu xy)
    exact same ▸ xt
  intro i x ix y xy
  obtain_dep ⟨u,iu,xu⟩ := first.2.2 i x ix
  obtain_dep ⟨t,it,xt⟩ := second.2.2 i x ix
  have same := ((cl.2 _ _ it).2.2.1 _ iu).trans (first.1.function.1.2 _ _ _ xu xy)
  exact same ▸ xt

theoremₛ input_triangle
    (gen : IdleGenerated_d pairs D U Φ H O z Ψ H)
    (last : RandomStage_d pairs w P E J c K₁ B₁ o A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁)
    (ff : fn L D E)
    (first : InputPath_d pairs H O z Φ Ψ H₂ O₂ b Φ₂ Ψ₂ A F)
    (next : InputPath_d pairs H₂ O₂ b Φ₂ Ψ₂ H₁ O₁ o Φ₁ Ψ₁ B G)
    (direct : InputPath_d pairs H O z Φ Ψ H₁ O₁ o Φ₁ Ψ₁ L N)
    (comp : Composite_d M A B L) : Composite_d M F G N := by
  obtain_dep ⟨T,path,full⟩ := input_path_compose Z first next comp
  exact input_path_unique Z gen last ff full direct ▸ path

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
