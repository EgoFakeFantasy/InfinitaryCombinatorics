import PredictionPieces

/-! Two sufficient conditions for the successor rule, in object ZFC. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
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
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Escape
local_alias "says" => Escape.Says_d M
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate GoodLaw_d / goodLaw_m () in M using I₀ :=
  ⟪∀ w κ A P Q, Formula.satisfies_isOmega_iff(w) → Target_d(w,κ) →
    preord_sat_l(P,Q) →
    ((∃ ν ∈ κ, ∃ C, dense_set_sat_l(P,Q,P,C) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(C,ν)) ∨
      (Centered.Sigma_d(w,P,Q) ∧ Compact_d(w,A))) →
    Good_d(w,κ,A,P,Q)⟫

noncomputable def goodLaw : Sentence := ⟨goodLaw_m,goodLaw_m_freeClosed⟩

theoremₛ derives_good : Derives ZFC goodLaw := by
  apply Values.derive_on_countable_grounds
  intro M Z _ _ η
  apply (goodLaw_sat_l (pairing Z) Z.1 η).mpr
  intro w κ A P Q hw target pre test
  rcases test with ⟨ν,lt,C,dense,sz⟩ | ⟨center,compact⟩
  · exact dense_good Z target.1 lt pre dense sz
  exact centered_good Z hw target pre center compact

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
