import MaximumTransport
import MixedInputs

/-! Object ZFC proves that a ccc forcing realizes Cichoń’s maximum. -/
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
open Guardrail.Preliminary
variable (τ : Sentence)

@[local simp] private theorem closed_sentence (σ : Sentence) : σ.formula.FreeClosed :=
  σ.freeClosed

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate CccBuild_d / cccBuild_m () bound in M using I, hE :=
  ⟪∃ w D V b, Formula.satisfies_isOmega_iff(w) ∧ cond_order_sat_l(D,V,D) ∧
    ccc_sat_l(w,D,V,D) ∧ b ∈ D ∧ (∀ p ∈ D, entry_sat_l(p,b,V)) ∧
    force_all_anchor_sat_l[⟨τ.formula,τ.freeClosed⟩] (rowₛ[],D,V,D)⟫

noncomputable def cccBuild : Sentence := ⟨cccBuild_m τ,cccBuild_m_freeClosed _⟩

/-- Produce the ccc order in object ZFC. The consumer sees the complete
diagram, interpreted at once in the same extension. -/
theoremₛ build_of_maximum (read : ∀ {N : Structure.{0}} (z : N.Models ZFC),
    MaximumAleph_d (pairing z) → ∀ η : Env N 0, Formula.satisfies η τ.formula) :
    Derives ZFC (cccBuild τ) := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  apply (cccBuild_sat_l τ (pairing C) C.1 η).mpr
  obtain_dep ⟨w,hw⟩ := ZF.exists_omega (ZFC.models_zf_l C)
  obtain_dep ⟨k,γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇,t,steps,gap,lt⟩ := aleph_targets C hw
  obtain_dep ⟨D,V,b,O,cc,hb,top,_,force⟩ :=
    construct C enum onto (realize_inputs C enum onto) w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ t
  refine ⟨w,D,V,b,hw,O,cc,hb,top,?_⟩
  intro p hp ne
  apply forces_countable_l O (ZFC.models_zf_l C) enum onto τ.formula τ.freeClosed _
    (fun i => Fin.elim0 i) hp ne
  intro H gen _ ξ _
  have gb := at_top O hb top gen
  have ez := preserves_zfc_l O C gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O (ZFC.models_zf_l C) gen gb
  exact read ez (read_aleph C O gen e chk full inj ez hw cc gb steps gap lt force) ξ

theoremₛ derives_maximumAleph : Derives ZFC (cccBuild maximumAleph) :=
  build_of_maximum maximumAleph fun z data η => (maximumAleph_sat_l (pairing z) z.1 η).mpr data

theoremₛ derives_maximum : Derives ZFC (cccBuild maximum) :=
  build_of_maximum maximum fun z data η => (maximum_sat_l (pairing z) z.1 η).mpr (forget_ladder z data)

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
