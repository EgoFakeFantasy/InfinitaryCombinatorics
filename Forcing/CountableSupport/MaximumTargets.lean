import PreliminaryLevels
import GuardrailSize

/-! Targets for the strict diagram without cardinal arithmetic hypotheses. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Matrix Submatrix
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
variable {θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ : M.Domain}

variable (M : Structure.{u}) in
/-- Nine strict edges, including both ends. -/
set_predicate Strict_d / strict_m (w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇) in M :=
  ⟪w ∈ ℓ₇ ∧ ℓ₇ ∈ ℓ₅ ∧ ℓ₅ ∈ ℓ₃ ∧ ℓ₃ ∈ ℓ₁ ∧ ℓ₁ ∈ ℓ₀ ∧ ℓ₀ ∈ ℓ₂ ∧ ℓ₂ ∈ ℓ₄ ∧ ℓ₄ ∈ ℓ₆ ∧ ℓ₆ ∈ γ⟫

theoremₛ advance (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w θ) :
    ∃ κ, M.IsHartogsNumber pairs κ θ ∧ M.IsInfiniteCardinal pairs w κ ∧
      Target_d pairs w κ ∧ M.mem θ κ ∧ M.MemberSubset θ κ := by
  obtain_dep ⟨κ,n⟩ := ZF.exists_hartogsNumber zf pairs θ
  have r := ZFC.hartogs_regular_l pairs Z hw inf n
  have lt := (n.2 θ inf.1.1).mpr (reflexive_size Z θ)
  have sub := n.1.transitive.memberSubset lt
  exact ⟨κ,n,⟨r.1,compose_size Z inf.2 (ZF.exists_inclusionInjection zf pairs sub)⟩,
    ⟨r,(n.2 w (hw.isOrdinal kp)).mpr inf.2⟩,lt,sub⟩

theoremₛ next_target (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w θ) :
    ∃ κ, M.IsInfiniteCardinal pairs w κ ∧ Target_d pairs w κ ∧ M.mem θ κ ∧ M.MemberSubset θ κ := by
  obtain_dep ⟨κ,_,rest⟩ := advance Z hw inf
  exact ⟨κ,rest⟩

/-- Any power set of an infinite cardinal supplies a strictly
larger target closed under countable powers. -/
theoremₛ continuum_target (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ) :
    ∃ γ, M.IsInfiniteCardinal pairs w γ ∧ Capacity_d pairs w γ ∧ M.mem μ γ ∧
      M.MemberSubset μ γ := by
  obtainₛ P,py := ⟪𝒫(μ)⟫
  obtain_dep ⟨γ,size⟩ := ZFC.cardinal_rep_l pairs Z P
  obtain_dep ⟨_,hi⟩ := size.2
  obtain_dep ⟨j,hj⟩ := size.2.symm zf pairs
  have pow := ZF.cardinalLess_powerSet zf pairs py
  have p : card P γ := ⟨j,hj.1⟩
  have lt := Guardrail.below_power Z inf py size
  obtainₛ S,sp := ⟪w ⟶ γ⟫ using pairs
  obtainₛ T,tp := ⟪w ⟶ P⟫ using pairs
  obtainₛ u,bij := ⟪idₛ(w)⟫ using pairs
  have bound := ZF.power_function_bound_l pairs zf hw inf inf.2 py tp
  have step := ZF.exists_functionSpaceTransportInjection zf pairs sp tp bij hi.1
  exact ⟨γ,⟨size.1,compose_size Z inf.2 (compose_size Z pow.1 p)⟩,
    ⟨S,sp,compose_size Z step (compose_size Z bound p)⟩,lt,size.1.1.transitive.memberSubset lt⟩

theoremₛ strict_targets (hw : M.IsOmega w) :
    ∃ γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇, Targets_d pairs w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ ∧ Strict_d M w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ := by
  obtain_dep ⟨ℓ₇,h₇,r₇,l₇,_⟩ := next_target Z hw (omega_size Z hw)
  obtain_dep ⟨ℓ₅,h₅,r₅,l₅,s₅⟩ := next_target Z hw h₇
  obtain_dep ⟨ℓ₃,h₃,r₃,l₃,s₃⟩ := next_target Z hw h₅
  obtain_dep ⟨ℓ₁,h₁,r₁,l₁,s₁⟩ := next_target Z hw h₃
  obtain_dep ⟨ℓ₀,h₀,r₀,l₀,s₀⟩ := next_target Z hw h₁
  obtain_dep ⟨ℓ₂,h₂,r₂,l₂,s₂⟩ := next_target Z hw h₀
  obtain_dep ⟨ℓ₄,h₄,r₄,l₄,s₄⟩ := next_target Z hw h₂
  obtain_dep ⟨ℓ₆,h₆,r₆,l₆,s₆⟩ := next_target Z hw h₄
  obtain_dep ⟨γ,h,p,lt,sub⟩ := continuum_target Z hw h₆
  exact ⟨γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇,⟨hw,h,p,r₀,r₁,r₂,r₃,r₄,r₅,r₆,r₇,s₅,s₃,s₁,s₀,s₂,s₄,s₆,sub⟩,
    l₇,l₅,l₃,l₁,l₀,l₂,l₄,l₆,lt⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
