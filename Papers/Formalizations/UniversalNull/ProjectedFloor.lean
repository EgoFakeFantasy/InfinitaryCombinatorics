import Formalizations.UniversalNull.HighDigit
import Formalizations.UniversalNull.ActualLive
import Formalizations.UniversalNull.MarkFloor
import Formalizations.UniversalNull.ProjectedDigits

/-! A positive lower bound survives every lifted input path on the inverse image of the original open. -/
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
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ o A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (pq : Projection_d pairs B R B₀ R₀ q)
    (sec : Section_d pairs B R B₀ R₀ q Δ)
    (path : InputPath_d pairs K₀ E₀ o Φ₁ Ψ₁ D V z Φ Ψ Δ h)
open Samples Samples.Mesh Samples.Pricing Samples.Average Birth
variable {Q₀ : M.Domain}
    (table₀ : ActualTable_d zf w B₀ R₀ b₀ W₀ t₀ A₀ T₀ K₀ F₀ o E₀ K₃ Q₀ X₀)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)

include Z hw py onto old stage pq sec path table₀ table in
theoremₛ projected_floor (xx : ent X x h)
    (hl : M.mem L K₃) (hp : ∀ p, M.mem p U → ∃ r, M.mem r L ∧ ent p r q)
    (lower : MarkFloor_d M w X₀ X L) : MarkFloor_d M w X₁ x U := by
  have real := actual_realizations Z old table₀
  have agree := projected_digits Z hw py enum onto old stage pq sec path table₀ table
  obtain_dep ⟨_,_,_,_,_,_,_,tab₀⟩ := table₀
  obtain_dep ⟨_,_,_,_,_,_,_,tab⟩ := table
  obtain_dep ⟨ord,_,_,base,_,_⟩ := old
  obtain_dep ⟨_,_,_,reg,_⟩ := stage
  obtain_dep ⟨m,hm,test⟩ := lower
  let i : Mesh Z hw := ⟨m,hm⟩
  refine ⟨_,(finer Z i).mem,?_⟩
  rintro d hd J mk ⟨p,pu,pj⟩
  obtain_dep ⟨r,rl,pr⟩ := hp p pu
  obtain_dep ⟨v,a,I,vr,vi,ha,ma,l,la,b,bl⟩ :=
    high_digit Z hw enum onto ord base tab₀ real (path.1.function.input_mem_of_pairMember xx)
      hl rl i test
  obtain_dep ⟨s,hs,sp,sv⟩ := pq.2.2.2 _ _ pr _ vr.1 vr.2.2
  have hj := mark_mem tab (path.1.function.output_mem_of_pairMember xx) (finer Z i).mem hd mk
  have op := (reg.1 _).mp hj
  have sj := op.2.1 _ _ (op.1 _ pj).1 ⟨hs,proper Z hs,sp⟩ pj
  have ap := agree _ _ xx _ (finer Z i).mem _ ha _ hd _ _ ma mk ⟨s,sj,v,vi,sv⟩
  exact (ap.1 l la).elim (fun ld => ⟨l,ld⟩) (fun eq => ⟨b,eq ▸ bl⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
