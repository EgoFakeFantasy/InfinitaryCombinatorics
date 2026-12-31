import HullLarger
import HullSchedule

/-! Construct all nine auxiliary cardinals under only the target hypotheses. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Target_d / target_m (w δ) in M using I :=
  ⟪Formula.satisfies_isRegularCardinal_iff(δ) ∧ w ∈ δ⟫

set_predicate Targets_d / targets_m (w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isInfiniteCardinal_iff(w,γ) ∧
    Capacity_d(w,γ) ∧ Target_d(w,ℓ₀) ∧ Target_d(w,ℓ₁) ∧ Target_d(w,ℓ₂) ∧ Target_d(w,ℓ₃) ∧
    Target_d(w,ℓ₄) ∧ Target_d(w,ℓ₅) ∧ Target_d(w,ℓ₆) ∧ Target_d(w,ℓ₇) ∧
    ℓ₇ ⊆ ℓ₅ ∧ ℓ₅ ⊆ ℓ₃ ∧ ℓ₃ ⊆ ℓ₁ ∧ ℓ₁ ⊆ ℓ₀ ∧ ℓ₀ ⊆ ℓ₂ ∧ ℓ₂ ⊆ ℓ₄ ∧ ℓ₄ ⊆ ℓ₆ ∧ ℓ₆ ⊆ γ⟫

set_predicate Preparation_d / preparation_m (α w γ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇) in M using I :=
  ⟪Schedule_d(w,γ,θ₀,θ₁,θ₂,θ₃,θ₄,θ₅,θ₆,θ₇,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇) ∧
    Larger_d(w,θ₀,α) ∧
    Formula.satisfies_isRegularCardinal_iff(θ₀) ∧
    Formula.satisfies_isRegularCardinal_iff(θ₁) ∧
    Formula.satisfies_isRegularCardinal_iff(θ₂) ∧
    Formula.satisfies_isRegularCardinal_iff(θ₃) ∧
    Formula.satisfies_isRegularCardinal_iff(θ₄) ∧
    Formula.satisfies_isRegularCardinal_iff(θ₅) ∧
    Formula.satisfies_isRegularCardinal_iff(θ₆) ∧
    Formula.satisfies_isRegularCardinal_iff(θ₇)⟫
end

theoremₛ grow_size (step : Larger_d pairs w μ θ) (size : card γ μ) : card γ θ :=
  compose_size Z size (ZF.exists_inclusionInjection zf pairs
    (step.1.1.1.transitive.memberSubset step.2.2.1))

theoremₛ configure (hw : M.IsOmega w) (step : Larger_d pairs w μ θ)
    (inf : M.IsInfiniteCardinal pairs w μ) (smallδ : card δ θ) (t : Target_d pairs w δ) :
    Parameters_d pairs w w μ θ δ :=
  ⟨hw,inf,step.2.1,step.2.2.1,step.2.2.2,t.1,smallδ,t.2,inf.2⟩

variable {θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ : M.Domain}

/-- Supply all auxiliary cardinals from the desired targets.
There is no assumption on the exponentiation of intermediate
cardinals and no regularity assumption on γ. -/
theoremₛ prepare (targets : Targets_d pairs w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇) :
    ∃ α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇,
      Preparation_d pairs α w γ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ := by
  obtain ⟨hw,inf,pow,t₀,t₁,t₂,t₃,t₄,t₅,t₆,t₇,b₇,b₅,b₃,b₁,b₀,b₂,b₄,b₆⟩ := targets
  have le₆ : card ℓ₆ γ := ZF.exists_inclusionInjection zf pairs b₆
  have le₄ : card ℓ₄ γ := compose_size Z (ZF.exists_inclusionInjection zf pairs b₄) le₆
  have le₂ : card ℓ₂ γ := compose_size Z (ZF.exists_inclusionInjection zf pairs b₂) le₄
  have le₀ : card ℓ₀ γ := compose_size Z (ZF.exists_inclusionInjection zf pairs b₀) le₂
  have le₁ : card ℓ₁ γ := compose_size Z (ZF.exists_inclusionInjection zf pairs b₁) le₀
  have le₃ : card ℓ₃ γ := compose_size Z (ZF.exists_inclusionInjection zf pairs b₃) le₁
  have le₅ : card ℓ₅ γ := compose_size Z (ZF.exists_inclusionInjection zf pairs b₅) le₃
  have le₇ : card ℓ₇ γ := compose_size Z (ZF.exists_inclusionInjection zf pairs b₇) le₅
  obtain_dep ⟨θ₇,h₇⟩ := larger Z hw inf
  obtain_dep ⟨θ₆,h₆⟩ := larger Z hw h₇.2.1
  obtain_dep ⟨θ₅,h₅⟩ := larger Z hw h₆.2.1
  obtain_dep ⟨θ₄,h₄⟩ := larger Z hw h₅.2.1
  obtain_dep ⟨θ₃,h₃⟩ := larger Z hw h₄.2.1
  obtain_dep ⟨θ₂,h₂⟩ := larger Z hw h₃.2.1
  obtain_dep ⟨θ₁,h₁⟩ := larger Z hw h₂.2.1
  obtain_dep ⟨θ₀,h₀⟩ := larger Z hw h₁.2.1
  obtain_dep ⟨α,top⟩ := larger Z hw h₀.2.1
  have g₇ : card γ θ₇ := grow_size Z h₇ (reflexive_size Z γ)
  have g₆ : card γ θ₆ := grow_size Z h₆ g₇
  have g₅ : card γ θ₅ := grow_size Z h₅ g₆
  have g₄ : card γ θ₄ := grow_size Z h₄ g₅
  have g₃ : card γ θ₃ := grow_size Z h₃ g₄
  have g₂ : card γ θ₂ := grow_size Z h₂ g₃
  have g₁ : card γ θ₁ := grow_size Z h₁ g₂
  have g₀ : card γ θ₀ := grow_size Z h₀ g₁
  have r := reflexive_size Z w
  have final : Parameters_d pairs w w w γ ℓ₇ :=
    ⟨hw,⟨ZF.omega_cardinal_l pairs zf hw,r⟩,inf,b₆ _ (b₄ _ (b₂ _ (b₀ _
      (b₁ _ (b₃ _ (b₅ _ (b₇ _ t₇.2))))))),pow,t₇.1,le₇,t₇.2,r⟩
  exact ⟨α,θ₀,θ₁,θ₂,θ₃,θ₄,θ₅,θ₆,θ₇,
    ⟨configure Z hw h₀ h₁.2.1 (compose_size Z le₀ g₀) t₀,
     configure Z hw h₁ h₂.2.1 (compose_size Z le₁ g₁) t₁,
     configure Z hw h₂ h₃.2.1 (compose_size Z le₂ g₂) t₂,
     configure Z hw h₃ h₄.2.1 (compose_size Z le₃ g₃) t₃,
     configure Z hw h₄ h₅.2.1 (compose_size Z le₄ g₄) t₄,
     configure Z hw h₅ h₆.2.1 (compose_size Z le₅ g₅) t₅,
     configure Z hw h₆ h₇.2.1 (compose_size Z le₆ g₆) t₆,
     configure Z hw h₇ inf (compose_size Z le₇ g₇) t₇,
     final,b₇,b₅,b₃,b₁,b₀,b₂,b₄,b₆⟩,
    top,h₀.1,h₁.1,h₂.1,h₃.1,h₄.1,h₅.1,h₆.1,h₇.1⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PrepareLaw_d / prepareLaw_m () in M using I :=
  ⟪∀ w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇, Targets_d(w,γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇) →
    ∃ α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇,
      Preparation_d(α,w,γ,θ₀,θ₁,θ₂,θ₃,θ₄,θ₅,θ₆,θ₇,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇)⟫

noncomputable def preparationLaw : Sentence := ⟨prepareLaw_m,prepareLaw_m_freeClosed⟩

theoremₛ derives_preparation : Derives ZFC preparationLaw := by
  apply Values.derive_on_countable_grounds
  intro M C _ _ η
  exact (prepareLaw_sat_l (pairing C) C.1 η).mpr fun _ _ _ _ _ _ _ _ _ _ => prepare C

end Submatrix
end InfinitaryCombinatorics.CountableSupport
