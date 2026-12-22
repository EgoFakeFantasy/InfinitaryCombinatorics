import Formalizations.UniversalNull.RandomStage
import Formalizations.UniversalNull.PetalBounds
import Formalizations.UniversalNull.SmallSubsets

/-! Select one small full-random presentation per positive order. Its Boolean values may have high rank because the pool contains arbitrary names. -/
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
open Forest Insertion Samples BooleanZF Compression Support
open RandomInput Samples.Pricing
variable {Γ Δ Ω Θ Ξ Φ Ψ : M.Domain}
    (ia : M.IsInfiniteCardinal pairs w a) (sk : Ground.Level_d pairs a k)
    (ik : M.IsInfiniteCardinal pairs w k)

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate StageRequest_d / stageRequest_m (w P u a d H O) in M using I₀ :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(H,a) ∧ ∃ E r J c,
    kpair_sat_l(d,E,r) ∧ kpair_sat_l(r,J,c) ∧
    ∃ K B A T t W C S y f G N l Ψ Φ, randomStage_sat_l(w,P,E,J,c,K,B,u,A,T,t,W,C,S,y,f,H,O,G,N,l,Ψ,Φ)⟫

set_predicate StageChoice_d / stageChoice_m (Y d w P u a) bound in M using I₀ :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(Y,a) ∧
    ((∃ H O, StageRequest_d(w,P,u,a,d,H,O)) →
      ∃ H O, StageRequest_d(w,P,u,a,d,H,O) ∧ H ⊆ Y ∧ O ∈ Y)⟫

set_predicate StageCover_d / stageCover_m (w P u a X Y) in M using I₀ :=
  ⟪∀ d ∈ X, (∃ H O, StageRequest_d(w,P,u,a,d,H,O)) →
    ∃ H O, StageRequest_d(w,P,u,a,d,H,O) ∧ H ⊆ Y ∧ O ∈ Y⟫
end

include hw ia ik in
theoremₛ select_stages (P u : M.Domain) (sx : card X k) (ak : card a k) :
    ∃ Y, card Y k ∧ StageCover_d pairs w P u a X Y := by
  let ρ := ((((Definable.nilEnv w).push a).push u).push P).push w
  let φ : BinarySchema 4 := {code := closedₛ[stageChoice_m_freeClosed] stageChoice_m}
  have test d Y : φ.denote ρ d Y ↔ StageChoice_d pairs Y d w P u a :=
    readₛ stageChoice_sat_l pairs Z.1 zf ((ρ.push d).push Y)
  obtain_dep ⟨A,f,ff,law⟩ := ZFC.collect_choice_l pairs Z φ ρ X (by
    intro d _
    by_cases ex : ∃ H O, StageRequest_d pairs w P u a d H O
    · obtain_dep ⟨H,O,r⟩ := ex
      obtainₛ W,two := ⟪{O,O}⟫
      obtainₛ Y,un := ⟪H ∪ W⟫
      have sw := ZF.finite_countable_l pairs zf hw (Guardrail.finite_pair Z hw two)
      exact ⟨Y,(test _ _).mpr ⟨ZF.infinite_union_two_l pairs zf hw ia r.1 (CantorMass.trans Z sw ia.2) un,
        fun _ => ⟨H,O,r,fun _ h => (un _).mpr (.inl h),(un _).mpr (.inr ((two _).mpr (.inl rfl)))⟩⟩⟩
    exact ⟨a,(test _ _).mpr ⟨CantorMass.refl Z a,fun e => (ex e).elim⟩⟩)
  obtainₛ F,ran := ⟪ranₛ(f)⟫ via ff.1,ff.2.1
  obtainₛ Y,un := ⟪⋃F⟫
  refine ⟨Y,ZFC.infinite_union_l pairs Z hw ik (CantorMass.trans Z (family_size Z ff ran) sx) un ?_,?_⟩
  · intro V hv
    obtain_dep ⟨d,dv⟩ := (ran _).mp hv
    exact CantorMass.trans Z ((test _ _).mp (law _ _ dv)).1 ak
  intro d hd ex
  obtain_dep ⟨V,_,dv⟩ := ff.2.2 _ hd
  obtain_dep ⟨H,O,r,hv,ov⟩ := ((test _ _).mp (law _ _ dv)).2 ex
  have vy : M.MemberSubset V Y := fun _ h => (un _).mpr ⟨V,(ran _).mpr ⟨d,dv⟩,h⟩
  exact ⟨H,O,r,fun _ h => vy _ (hv _ h),vy _ ov⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
