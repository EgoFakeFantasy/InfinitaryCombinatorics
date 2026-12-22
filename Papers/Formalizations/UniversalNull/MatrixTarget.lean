import Formalizations.UniversalNull.OpenTestCode
import Formalizations.UniversalNull.MatrixCapture
import Formalizations.UniversalNull.ChartPersistence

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
open RandomInput

section
variable (M : Structure.{u})
set_predicate PointRead_d / pointRead_m (w H G i x) in M :=
  ⟪∀ n, n ∈ x ↔ n ∈ w ∧ ∃ q ∈ G, rowBit_sat_l(H,i,n,q)⟫

set_predicate Strikes_d / strikes_m (w H G δ f U) in M :=
  ⟪∃ i ∈ δ, ∃ y x, entry_sat_l(y,x,f) ∧ ¬ enters_sat_l(w,U,y) ∧ PointRead_d(w,H,G,i,x)⟫
end

section
variable (J₀ : kpair_convention_l.Interpretation M)
set_predicate SamplerRange_d / samplerRange_m (w T j H G δ f) in M using J₀ :=
  ⟪(∃ P, Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isFunctionFromTo_iff(f,P,P)) ∧
    RandomInput.uniform_sat_l(w,f) ∧ RandomInput.separates_sat_l(w,f) ∧
    ∀ U, testCode_sat_l(w,T,j,U) → strikes_sat_l(w,H,G,δ,f,U)⟫

set_predicate FoundSampler_d / foundSampler_m (G H c T j w) bound in M using J₀ :=
  ⟪∃ δ ∈ c, ∃ f, SamplerRange_d(w,T,j,H,G,δ,f)⟫

set_predicate MissedCode_d / missedCode_m (U f G H δ T j w) bound in M using J₀ :=
  ⟪testCode_sat_l(w,T,j,U) ∧ ¬ strikes_sat_l(w,H,G,δ,f,U)⟫
end

include Z in
theoremₛ sampled_points (sc : M.IsCardinalSuccessor pairs c k) (dc : M.mem δ c)
    (ff : M.IsSetInjectionFromTo pairs F c P)
    (inside : ∀ i x, ent i x F → M.mem x X)
    (read : ∀ i x, ent i x F → PointRead_d M w H G i x) :
    ∃ Y, M.MemberSubset Y X ∧ card Y k ∧
      ∀ f U, Strikes_d M w H G δ f U →
        ∃ y, ¬ Enters_d M w U y ∧ ∃ x, M.mem x Y ∧ ent y x f := by
  have sub := sc.1.1.transitive.memberSubset dc
  obtainₛ g,fg,rule := ⟪i ∈ δ ↦ x ∈ P | entry_sat_l(i,x,F)⟫ using pairs
  case total => exact fun i hi => (ff.1.2.1 i).mp (sub _ hi)
  case unique => exact fun i _ => ff.1.1.2 i
  case bound => exact fun _ _ _ ix => ff.1.output_mem_of_pairMember ix
  obtainₛ Y,ran := ⟪ranₛ(g)⟫
  refine ⟨Y,?_,CantorMass.trans Z (family_size Z fg ran) (ZF.cardinal_succ_bound_l pairs zf sc dc),?_⟩
  · intro x hx
    obtain_dep ⟨i,ix⟩ := (ran _).mp hx
    exact inside _ _ ((rule _ _).mp ix).2
  rintro f U ⟨i,hi,y,x,yx,out,pt⟩
  obtain_dep ⟨v,_,iv⟩ := fg.2.2 i hi
  have other := read _ _ ((rule _ _).mp iv).2
  have eq := Z.1.eq_of_same_members x v fun n => (pt n).trans (other n).symm
  exact ⟨y,out,x,(ran x).mpr ⟨i,eq.symm ▸ iv⟩,yx⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
