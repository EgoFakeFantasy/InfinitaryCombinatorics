import HullSimultaneous

/-! The single-round theorem for arbitrary internal families of orders. -/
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
variable (I : kpair_convention_l.Interpretation M) in
set_predicate ThinningLaw_d / thinningLaw_m () in M using I :=
  ⟪∀ w ν μ θ δ A F J R, Parameters_d(w,ν,μ,θ,δ) →
    Formula.satisfies_cardinalLessOrEqual_iff(A,θ) → Rule_d(ν,F) →
    Orders_d(θ,J) → Formula.satisfies_cardinalLessOrEqual_iff(R,θ) →
    ∃ f H, Thinning_d(A,μ,θ,δ,J,R,f,H) ∧ Stable_d(ν,F,H) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(H,θ) ∧ A ⊆ H ∧
      (∀ D E, entry_sat_l(D,E,J) → ∀ X, Trace_d(D,H,X) → Cones.index_sat_l(X,E,δ,δ)) ∧
      ∀ D E, entry_sat_l(D,E,R) → ∀ X, Trace_d(D,H,X) →
        ∀ κ, Formula.satisfies_isOrdinal_iff(κ) → κ ⊆ δ →
        Formula.satisfies_cardinalLessOrEqual_iff(κ,μ) →
        Cones.directed_sat_l(D,E,κ) → Cones.directed_sat_l(X,E,κ)⟫

noncomputable def thinningLaw : Sentence := ⟨thinningLaw_m,thinningLaw_m_freeClosed⟩

/-- A single round with any internal family of orders. -/
theoremₛ derives_thinning : Derives ZFC thinningLaw := by
  apply Values.derive_on_countable_grounds
  intro M C _ _ η
  apply (thinningLaw_sat_l (pairing C) C.1 η).mpr
  intro w ν μ θ δ A F J R cfg seed rule orders size
  obtain_dep ⟨f,H,thin,st⟩ := thinning C cfg seed rule orders size
  obtain_dep ⟨G,h⟩ := thin.1
  have reg := cfg.2.2.2.2.2.1
  exact ⟨f,H,thin,st,h.2.2.2.1,h.2.2.2.2,fun _ _ de _ tr => trace_index C reg h de tr,
    fun _ _ de _ tr _ => union_directed C reg thin de tr⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
