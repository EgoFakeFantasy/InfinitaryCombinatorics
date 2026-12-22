import Formalizations.UniversalNull.DenseRates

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

theoremₛ rate_on_opens (reg : Regular_d M C S A R z) (alg : BooleanZF.Cba_d pairs A R z)
    (rate : Rating_d pairs w C S H) :
    ∃ σ, Probability_d pairs w A R z σ ∧
      ∀ p X r, Rpr_d C S C p X → (ent p r H ↔ ent X r σ) := by
  obtain_dep ⟨B,T,o,f,ro,base,prob,law⟩ := rate
  have eq : B = A := Z.1.eq_of_same_members _ _ fun X => (ro.1 X).trans (reg.1 X).symm
  subst B
  obtainₛ j,fj,id := ⟪x ∈ A ↦ y ∈ A | y = x⟫ using pairs
  have bij : M.IsSetBijectionFromTo pairs j A A :=
    ⟨⟨fj,fun _ _ _ h g => ((id _ _).mp h).2.symm.trans ((id _ _).mp g).2⟩,
      fun x hx => ⟨x,hx,(id _ _).mpr ⟨hx,rfl⟩⟩⟩
  have order a b x y (ax : ent a x j) (by' : ent b y j) : ent x y R ↔ ent a b T := by
    obtain ⟨_,rfl⟩ := (id _ _).mp ax
    obtain ⟨_,rfl⟩ := (id _ _).mp by'
    exact (reg.2.2 _ _).trans (ro.2.2 _ _).symm
  obtain_dep ⟨σ,ps,matchσ⟩ := carry_probability Z base alg bij order prob
  exact ⟨σ,ps,fun _ _ r pX => (rate_at Z law pX r).trans
    (matchσ _ _ ((id _ _).mpr ⟨(reg.1 _).mpr pX.1,rfl⟩) _)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
