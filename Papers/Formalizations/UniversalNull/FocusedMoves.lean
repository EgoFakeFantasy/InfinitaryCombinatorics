import Formalizations.UniversalNull.SourceGap
import Formalizations.UniversalNull.PrefixPlacement
import Formalizations.UniversalNull.PrefixPartition

/-! The selected sources and their nearby targets force the move to be local. -/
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
open Prefix RandomInput Forest Insertion
variable {Γ Γ₁ Φ Ψ : M.Domain}

section
variable (M : Structure.{u})
set_predicate OffSelection_d / offSelection_m (w P Y σ) in M :=
  ⟪∀ k ∈ w, ∀ x ∈ P, ¬ entry_sat_l(k,x,Y) → Prefix.point_sat_l(σ,k,x,k,x)⟫

set_predicate LocalOnly_d / localOnly_m (w P i σ) in M :=
  ⟪∀ k ∈ w, ¬ Formula.satisfies_extensionalEq_iff_eq(k,i) → ∀ x ∈ P, Prefix.point_sat_l(σ,k,x,k,x)⟫
end

theoremₛ key_only (key : ∀ k x, ent k x Y ↔ k = i ∧ M.mem x U)
    (idle : OffSelection_d M w P Y σ) : LocalOnly_d M w P i σ :=
  fun k hk ne x hx => idle k hk x hx fun h => ne (((key k x).mp h).1)

include hw py in
theoremₛ off_selection (hm : M.mem m w) (jm : M.mem j m)
    (sel : Selected_d M P K j Y) (src : Sources_d M K j m Y L)
    (targets : Targets_d pairs P j L Q) (jn : M.MemberSubset j n)
    (send : Sends_d pairs w P L Q n σ) : OffSelection_d M w P Y σ := by
  intro i hi x hx miss
  apply send.2 i hi x hx
  intro c hc r a y ct cy
  obtain ⟨ik,eq,am,ia,_⟩ := source_info src hc ct
  subst r
  have wo := hw.isOrdinal kp
  have ap := (py a).mpr (fun t ht => wo.transitive m hm t (am t ht))
  have ne (ag : Agree_d M j a x) := miss ((sel i ik a ap x hx ag).mp ia)
  have ay := (targets.2 _ hc _ _ _ _ ct cy).1
  exact ⟨fun ag => ne (trim ((wo.mem hm).transitive.memberSubset jm) ag),
    fun ag => ne (link ay (trim jn ag))⟩

include Z in
theoremₛ local_graph (w P Y Γ : M.Domain) :
    ∃ Γ₁, ∀ σ γ, ent σ γ Γ₁ ↔ ent σ γ Γ ∧ OffSelection_d M w P Y σ := by
  obtainₛ Γ₁,cut := ⟪t ∈ Γ | ∃ σ γ, kpair_sat_l(t,σ,γ) ∧ offSelection_sat_l(w,P,Y,σ)⟫
  refine ⟨Γ₁,?_⟩
  intro σ γ
  constructor
  · rintro ⟨t,ts,ht⟩
    obtain_dep ⟨tg,u,v,tu,idle⟩ := (cut t).mp ht
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ts tu
    exact ⟨⟨t,ts,tg⟩,idle⟩
  rintro ⟨⟨t,ts,ht⟩,idle⟩
  exact ⟨t,ts,(cut t).mpr ⟨ht,σ,γ,ts,idle⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
