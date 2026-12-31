import Formalizations.UniversalNull.ClonePattern
import Formalizations.UniversalNull.DenseProbability
import PredictionDense
import Formalizations.UniversalNull.CopyCounts

/-! A finite set of prescriptions may use different codes for the same real. One trial meets all of them via a common earlier stage. -/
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
open Samples.Pricing Samples.Disintegration Birth Samples.Mesh

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Patch_d / patch_m (w g P E m D) in M using I₀ :=
  ⟪∀ X ∈ E, ∀ r, entry_sat_l(X,r,g) → ∃ s, unitReal_sat_l(w,s) ∧ valueEq_sat_l(r,s) ∧
    ∀ n ∈ m, ∀ k l, entry_sat_l(n,k,s) → countCell_sat_l(P,X,n,l,D) →
    upToThree_sat_l(k,l) ∧ upToThree_sat_l(l,k)⟫
end

include hw in
theoremₛ copy_patch (fe : fin E) (fk : fn k E A)
    (alg : BooleanZF.Cba_d pairs A R o) (pr : Probability_d pairs w A R o f)
    (all : Samples.Copies_d pairs w B S z K P) (space : TrialSpace_d pairs w K N)
    (lift : ∀ U, State_d pairs A R o U → ∃ H, State_d pairs B S z H ∧
      ∀ X Y, ent X Y k → (M.mem X H ↔ M.mem Y U))
    (prices : ∀ X Y r, ent X Y k → ent X r g → ∃ s, ent Y s f ∧ ValueEq_d M r s)
    (hm : M.mem m w) : ∃ T, M.mem T N ∧ Patch_d pairs w g P E m T := by
  obtain_dep ⟨E₀,_,fe₀,ran⟩ := Guardrail.Prediction.finite_range Z hw fe fk
  obtain ⟨J,F,panel⟩ := Samples.copies Z w A R o
  obtainₛ I,space₀ := ⟪D ∈ 𝒫(J) | finite_sat_l(w,D) ∧ ∃ j, j ∈ D⟫ using pairs
  obtain ⟨D,di,test⟩ := trial_mesh Z hw alg.toBoolean_d pr panel (I := I) space₀ fe₀ hm
  obtain ⟨dj,fd,inh⟩ := (space₀ _).mp di
  obtain ⟨T,tn,c⟩ := clone_pattern Z hw panel.1 all space lift dj fd inh E
  have ft := ((space _).mp tn).2.1
  refine ⟨T,tn,?_⟩
  intro X hx r xr
  obtain_dep ⟨Y,hy,xy⟩ := fk.2.2 _ hx
  obtain ⟨s,ys,eq⟩ := prices _ _ _ xy xr
  refine ⟨s,(pr.2.1 _ _ ys).1,eq,?_⟩
  intro n hn a b na cell
  exact test _ (ran _ _ xy) hy _ hn _ _ _ ys na
    (copy_cell Z hw ft fd c hx xy ((hw.isOrdinal kp).transitive _ hm _ hn) cell)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
