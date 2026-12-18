import HullClosure

/-! Promoting closure rules and closing arbitrary seeds in object ZFC. -/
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
/-- Forget the entries on inputs too large for the original
rule. Otherwise its output bound need not survive promotion. -/
theoremₛ promote (le : card ν θ) (r : Rule_d pairs ν F) :
    ∃ G, Rule_d pairs θ G ∧
      ∀ H, Stable_d pairs ν G H → Stable_d pairs ν F H := by
  obtainₛ G,law := ⟪u ∈ F | ∃ A y, kpair_sat_l(u,A,y) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(A,ν)⟫ using pairs
  have read A y : ent A y G ↔ ent A y F ∧ card A ν := by
    constructor
    · rintro ⟨u,key,hu⟩
      obtain_dep ⟨h,B,z,k,s⟩ := (law u).mp hu
      exact ⟨⟨u,key,h⟩,(kpair_injective_l M k key).1 ▸ s⟩
    rintro ⟨⟨u,key,hu⟩,s⟩
    exact ⟨u,key,(law u).mpr ⟨hu,A,y,key,s⟩⟩
  refine ⟨G,?_,fun H st A sub sm y ay => st A sub sm y ((read A y).mpr ⟨ay,sm⟩)⟩
  intro A _
  by_cases h : card A ν
  · obtain_dep ⟨Y,sy,ok⟩ := r A h
    exact ⟨Y,compose_size Z sy le,fun y hy => ok y ((read A y).mp hy).1⟩
  exact ⟨θ,reflexive_size Z θ,fun y hy => (h ((read A y).mp hy).2).elim⟩

theoremₛ stable_down (le : card ν μ) (s : Stable_d pairs μ F H) :
    Stable_d pairs ν F H :=
  fun A sub sm => s A sub (compose_size Z sm le)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate HullLaw_d / hullLaw_m () in M using I :=
  ⟪∀ w μ θ F A, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isInfiniteCardinal_iff(w,μ) →
    Formula.satisfies_isInfiniteCardinal_iff(w,θ) → μ ∈ θ → Capacity_d(μ,θ) →
    Rule_d(θ,F) → Formula.satisfies_cardinalLessOrEqual_iff(A,θ) →
    ∃ H, Formula.satisfies_cardinalLessOrEqual_iff(H,θ) ∧ A ⊆ H ∧ Stable_d(μ,F,H)⟫

noncomputable def hullLaw : Sentence := ⟨hullLaw_m,hullLaw_m_freeClosed⟩

theoremₛ derives_hulls : Derives ZFC hullLaw := by
  apply Values.derive_on_countable_grounds
  intro M C _ _ η
  exact (hullLaw_sat_l (pairing C) C.1 η).mpr fun _ _ _ _ _ => hull C

end Submatrix
end InfinitaryCombinatorics.CountableSupport
