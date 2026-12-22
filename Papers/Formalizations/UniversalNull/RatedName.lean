import Formalizations.UniversalNull.FactorRate
import Formalizations.UniversalNull.SectionChoice

/-! Select one witness name at the top condition. The rate formula has five name parameters and twenty ground parameters. -/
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
open Forest Insertion BooleanZF Samples Samples.Pricing Samples.Average Samples.Disintegration Birth RandomInput
variable {Φ Ψ χ Δ Λ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
open YesMetaZFC.SetTheory.InnerModel
variable (od : Cond_order_d M B R B) (hb : M.mem b B)
    (top : ∀ p, M.mem p B → ent p b R)
local_alias "atB" => extension_l M zf B R B
local_alias "valB" => Qval_d M B R B
local_alias "ip" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

def rateVector (M : Structure.{u}) (w K H z D V F I J h g Λ Δ X χ Y L o δ j : M.Domain) : Fin 20 → M.Domain :=
  Surface.sp_cons w (Surface.sp_cons K (Surface.sp_cons H (Surface.sp_cons z (Surface.sp_cons D (Surface.sp_cons V (Surface.sp_cons F (Surface.sp_cons I (Surface.sp_cons J (Surface.sp_cons h (Surface.sp_cons g (Surface.sp_cons Λ (Surface.sp_cons Δ (Surface.sp_cons X (Surface.sp_cons χ (Surface.sp_cons Y (Surface.sp_cons L (Surface.sp_cons o (Surface.sp_cons δ (Surface.sp_cons j (Fin.elim0))))))))))))))))))))

variable (M : Structure.{u}) in
set_predicate RatedName_d / ratedName_m (B R b A T t σ s w K H z D V F I J h g Λ Δ X χ Y L o δ j) in M :=
  ⟪name_sat_l(B,s) ∧ ∃ w₃ K₃ H₃ z₃ D₃ V₃ F₃ I₃ J₃ h₃ g₃ Λ₃ Δ₃ X₃ χ₃ Y₃ L₃ o₃ δ₃ j₃,
    check_sat_l(b,w,w₃) ∧ check_sat_l(b,K,K₃) ∧ check_sat_l(b,H,H₃) ∧
    check_sat_l(b,z,z₃) ∧ check_sat_l(b,D,D₃) ∧ check_sat_l(b,V,V₃) ∧
    check_sat_l(b,F,F₃) ∧ check_sat_l(b,I,I₃) ∧ check_sat_l(b,J,J₃) ∧
    check_sat_l(b,h,h₃) ∧ check_sat_l(b,g,g₃) ∧ check_sat_l(b,Λ,Λ₃) ∧
    check_sat_l(b,Δ,Δ₃) ∧ check_sat_l(b,X,X₃) ∧ check_sat_l(b,χ,χ₃) ∧
    check_sat_l(b,Y,Y₃) ∧ check_sat_l(b,L,L₃) ∧ check_sat_l(b,o,o₃) ∧
    check_sat_l(b,δ,δ₃) ∧ check_sat_l(b,j,j₃) ∧
    force_closed_read_l[⟨factorRate_m,factorRate_m_freeClosed⟩]
      (rowₛ[s,σ,A,T,t,w₃,K₃,H₃,z₃,D₃,V₃,F₃,I₃,J₃,h₃,g₃,Λ₃,Δ₃,X₃,χ₃,Y₃,L₃,o₃,δ₃,j₃],B,R,B,b,B)⟫

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
