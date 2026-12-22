import Formalizations.UniversalNull.ForestNames
import Formalizations.UniversalNull.ForestPrefixPaths
import Formalizations.UniversalNull.RandomLayer

/-! A priced random extension of the forest with both columns, the complete sample and all support tests. -/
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
open Forest Insertion BooleanZF Support
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth
open Samples.Disintegration RandomInput Prefix Compression

section
variable (Z' : M.Models ZF)
local_alias "Ω₀" => kpair_interpretation_l M (And.left Z') (KP.exists_pair (ZF.modelsKP Z'))

set_predicate ForestSampling_d / forestSampling_m
    (w P N I₀ J₀ Λ z K₄ L₄ z₄ s R j v L d C W Y O e J i) in M using Ω₀,Z',Z'.1 :=
  ⟪∃ X₃ Y₃ D₃ V₃ I₃ J₃ C₃ Φ₃ Ψ₃ F₃ δ₃ j₃ h₃ X' A₃ T₃ b₃ W₃ K₃ c₃ f₃ E₃ L₃,
    positiveCarrier_sat_l(D₃,V₃,z,I₃,J₃,C₃) ∧
    randomStage_sat_l(w,P,e,J,C,X₃,Y₃,z,A₃,T₃,b₃,W₃,C₃,K₃,c₃,f₃,D₃,V₃,F₃,E₃,L₃,Ψ₃,Φ₃) ∧
    ratedInput_sat_l(w,P,N,I₀,J₀,Λ,e,J,C,X₃,Y₃,z,A₃,T₃,b₃,W₃,C₃,K₃,D₃,V₃,F₃,Φ₃,Y,O,z,δ₃,j₃,h₃,X') ∧
    ∃ H F ν Z₁ p₀ p₁, birthTable_sat_l(w,P,s,R,v,L,d,C,W,e,J,C,A₃,L₃,C₃,H) ∧
      (∀ q X, entry_sat_l(q,X,F) ↔ q ∈ s ∧ eventClosure_sat_l(C₃,K₃,H,q,X)) ∧
      BooleanZF.cbh_sat_l(K₄,L₄,z₄,D₃,V₃,z,ν) ∧
      (∀ a b x, entry_sat_l(a,x,ν) → entry_sat_l(b,x,ν) → Formula.satisfies_extensionalEq_iff_eq(a,b)) ∧
      (∀ x, x ∈ Z₁ ↔ ∃ a, entry_sat_l(a,x,ν)) ∧ Compression.old_sat_l(D₃,V₃,z,Z₁) ∧
      projectSection_sat_l(I₃,J₃,s,R,p₀,F) ∧
      (∀ a x, entry_sat_l(a,x,F) ↔ a ∈ s ∧ entry_sat_l(a,x,ν)) ∧
      projectSection_sat_l(I₃,J₃,e,J,p₁,Φ₃) ∧
      (∀ q a r y x, entry_sat_l(q,a,j) → entry_sat_l(q,r,i) → entry_sat_l(a,y,F) →
        entry_sat_l(r,x,Φ₃) → Formula.satisfies_extensionalEq_iff_eq(y,x)) ∧
      ∀ k ∈ w, ∀ μ, markRelation_sat_l(v,L,d,k,P,s,C,W,e,J,μ) →
        sampleSupport_sat_l(w,P,μ,s,R,e,J,k,D₃,V₃,z,Φ₃,F,Ψ₃)⟫
end

variable {I₀ J₀ g₀ Λ Θ O₀ K₄ L₄ z₄ : M.Domain}
    (basis : CellBasis_d pairs w P N O₀ I₀ J₀ z g₀ Λ Θ)
    (ord : Cond_order_d M v L v) (hd : M.mem d v) (top : ∀ p, M.mem p v → ent p d L)
    (names : ForestNames_d M w s G R b v L d A T t) (step : Two_step_d M v L v d A T U C K)
    (dst : Cond_order_d M C K C) (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ r, KPair_d M x p r)
    (op : OpenPart_d pairs C K Y O z e J W) (car : PositiveCarrier_d pairs Y O z e J C)
    (dense : Dmap_d C K C e J e W) (leg : ProjectSection_d pairs e J v L g i)
    (comp : Composite_d M W g f) (col : ProjectSection_d pairs s R v L G j)
    (labels : Cba_d pairs K₄ L₄ z₄) (labelPos : PositiveCarrier_d pairs K₄ L₄ z₄ s R b)

include hw py basis ord hd top names step dst coord op car dense leg comp col labels labelPos in
theoremₛ forest_sampling (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ForestSampling_d zf w P N I₀ J₀ Λ z K₄ L₄ z₄ s R j v L d C W Y O e J i := by
  have val := forest_values Z ord hd names
  obtain ⟨pre,_⟩ := relative_forces Z ord hd names.2.1 names.1 names.2.2.1 val enum onto
  have os := part_order Z labels (fun _ h => h) labelPos.1
  obtain_dep ⟨X₃,Y₃,D₃,V₃,I₃,J₃,C₃,Φ₃,Ψ₃,F₃,δ₃,j₃,h₃,X',_,_,pos,
    A₃,T₃,b₃,W₃,K₃,c₃,f₃,E₃,L₃,st,rated⟩ := random_layer Z hw py enum onto basis op.2.1 car
  refine ⟨X₃,Y₃,D₃,V₃,I₃,J₃,C₃,Φ₃,Ψ₃,F₃,δ₃,j₃,h₃,X',A₃,T₃,b₃,W₃,K₃,c₃,f₃,E₃,L₃,pos,st,rated,?_⟩
  exact forest_prefix_paths Z hw py ord step dst names.2.1 dense (open_part_order Z op) pre val
    names.2.2.1 os enum onto coord leg comp col op.2.1 car.1 st labels labelPos pos.1 names.1 top

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
