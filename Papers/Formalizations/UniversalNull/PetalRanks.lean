import Formalizations.UniversalNull.SupportRanks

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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)

variable (od : M.IsOrdinal δ) (oq : M.IsOrdinal q)
    (cut : ∀ z, (M.mem z q ∧ M.mem z X) ↔ (M.mem z δ ∧ M.mem z Y))
    (left : Or_subset_rank_d pairs X θ r) (right : Or_subset_rank_d pairs Y η s)

include od oq cut left right in
theoremₛ root_rank (xq : M.mem x q) (xi : ent x i r) : ent x i s := by
  obtainₛ U,meet := ⟪v ∈ X | v ∈ q⟫
  have side v : M.mem v U ↔ M.mem v Y ∧ M.mem v δ := by
    rw [meet,And.comm,cut,And.comm]
  obtain_dep ⟨α,t,root⟩ := or_subset_rank_l pairs zf oq (show M.MemberSubset U q from
    fun v h => ((meet _).mp h).2)
  have xu := (meet _).mpr ⟨left.2.1.1.1.input_mem_of_pairMember xi,xq⟩
  obtain_dep ⟨j,_,xj⟩ := root.2.1.1.1.2.2 _ xu
  obtain_dep ⟨l,_,xl⟩ := right.2.1.1.1.2.2 _ ((side _).mp xu).1
  obtain rfl := or_subset_rank_restrict_l pairs zf oq meet left root xi xj
  exact or_subset_rank_restrict_l pairs zf od side right root xl xj ▸ xl

include od oq cut left right in
theoremₛ paired_positions (xi : ent x i r) (yi : ent y i s) :
    (x = y ∧ M.mem x q ∧ M.mem y δ) ∨ (¬ M.mem x q ∧ ¬ M.mem y δ) := by
  by_cases xq : M.mem x q
  · have eq := right.2.1.1.2 _ _ _ (root_rank Z od oq cut left right xq xi) yi
    exact .inl ⟨eq,xq,eq ▸ ((cut x).mp ⟨xq,left.2.1.1.1.input_mem_of_pairMember xi⟩).1⟩
  refine .inr ⟨xq,fun yd => ?_⟩
  have eq := left.2.1.1.2 _ _ _ (root_rank Z oq od (fun z => (cut z).symm) right left yd yi) xi
  exact xq (eq ▸ ((cut y).mpr ⟨yd,right.2.1.1.1.input_mem_of_pairMember yi⟩).1)

include od oq cut left right in
theoremₛ common_position (xd : M.mem x δ) (xi : ent x i r) (xj : ent x j s) : i = j :=
  right.2.1.1.1.1.2 _ _ _ (root_rank Z od oq cut left right
    ((cut x).mpr ⟨xd,right.2.1.1.1.input_mem_of_pairMember xj⟩).1 xi) xj

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
