import Formalizations.UniversalNull.PoolView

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)

variable (M : Structure.{u}) in
set_predicate PoolRow_d / poolRow_m (t s H A C S) bound in M :=
  ⟪∃ v, entry_sat_l(s,v,H) ∧ ∀ p, mem_force_sat_l(C,S,C,p,v,A) → eq_force_sat_l(C,S,C,p,t,v)⟫

include Z oc in
theoremₛ pool_representative (pool : Name_pool_d M C A t W)
    (total : ∀ s, M.mem s E → ∃ v, ent s v H)
    (named : ∀ s v, ent s v H → Name_d M C v) :
    ∃ J, fn J E W ∧ ∀ s r, ent s r J → PoolRow_d M r s H A C S := by
  let ρ := ((((Definable.nilEnv E).push S).push C).push A).push H
  let φ : BinarySchema 4 := {code := closedₛ[poolRow_m_freeClosed] poolRow_m}
  have read s r : φ.denote ρ s r ↔ PoolRow_d M r s H A C S :=
    readₛ poolRow_sat_l M Z.1 ((ρ.push s).push r)
  obtain_dep ⟨J,fj,rule⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := E) (Y := W) (by
    intro s hs
    obtain_dep ⟨v,sv⟩ := total _ hs
    obtain_dep ⟨r,hr,eq⟩ := name_pool_represent_l oc zf pool (named _ _ sv)
    exact ⟨r,hr,(read _ _).mpr ⟨v,sv,eq⟩⟩)
  exact ⟨J,fj,fun s r sr => (read _ _).mp (rule _ _ sr)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
