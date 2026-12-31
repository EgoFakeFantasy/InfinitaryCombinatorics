import GuardrailFamily
import GuardrailSize

/-! The internal Engelking–Karłowicz theorem and the version for a successor length. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
variable (J : kpair_convention_l.Interpretation M) in
set_predicate ExtensionLaw_d / extensionLaw_m () in M using J :=
  ⟪∀ w ν μ, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isInfiniteCardinal_iff(w,ν) →
    Formula.satisfies_isInfiniteCardinal_iff(w,μ) → Capacity_d(ν,μ) →
    (∀ I X P, Formula.satisfies_isPowerSet_iff(P,μ) →
      Formula.satisfies_cardinalLessOrEqual_iff(I,P) →
      Formula.satisfies_cardinalLessOrEqual_iff(X,μ) → (∃ x, x ∈ X) →
      ∃ H, Formula.satisfies_cardinalLessOrEqual_iff(H,μ) ∧ Family_d(ν,I,X,H)) ∧
    ∀ α, ν ∈ μ → hartogs_sat_l(α,μ) → Capacity_d(ν,α) ∧
      ∀ I X, Formula.satisfies_cardinalLessOrEqual_iff(I,α) →
        Formula.satisfies_cardinalLessOrEqual_iff(X,μ) → (∃ x, x ∈ X) →
        ∃ H, Formula.satisfies_cardinalLessOrEqual_iff(H,μ) ∧ Family_d(w,I,X,H)⟫

noncomputable def extensionLaw : Sentence := ⟨extensionLaw_m,extensionLaw_m_freeClosed⟩

theoremₛ countable (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (big : M.IsInfiniteCardinal pairs w μ) (cap : Capacity_d pairs ν μ)
    (nxt : M.IsHartogsNumber pairs α μ) (index : card I α) (sx : card X μ)
    (some : ∃ x, M.mem x X) : ∃ H, card H μ ∧ Family_d pairs w I X H := by
  obtain_dep ⟨_,base⟩ := some
  obtainₛ P,py := ⟪𝒫(μ)⟫
  exact family Z hw ⟨ZF.omega_cardinal_l pairs zf hw,reflexive_size Z w⟩ big (smaller Z hw big cap inf.2) py
    (compose_size Z index (successor_below_power Z big nxt py)) sx base

theoremₛ derives_extension : Derives ZFC extensionLaw := by
  apply Values.derive_on_countable_grounds
  intro M C _ _ η
  apply (extensionLaw_sat_l (pairing C) C.1 η).mpr
  intro w ν μ hw inf big cap
  constructor
  · rintro I X P py index sx ⟨x,base⟩
    exact family C hw inf big cap py index sx base
  intro α lt nxt
  exact ⟨successor_capacity C hw big lt cap nxt,fun _ _ => countable C hw inf big cap nxt⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
