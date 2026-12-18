import GuardrailRealization
import GuardrailAdaptive

/-! The successor construction in the original proof system. Pair with the adaptive transfinite iteration theorem. -/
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
open FilterZF Stem.Limit
variable (I₀ : kpair_convention_l.Interpretation M) (hE : Extensional M) (φ : UnarySchema 1) in
set_predicate ChoiceLaw_d / choiceLaw_m () in M using I₀,hE,φ :=
  ⟪∀ w b δ P Y A H W E T Q B i S D V R o t L a,
    Formula.satisfies_isOmega_iff(w) → Fixed_d(w,b,δ,P,Y,A,H,W,E,T,Q,B) →
    i ∈ δ → Plan_d(S) → Formula.satisfies_isSequenceOfLength_iff(S,i) →
    Terminal_d(w,b,S,i,D,V) → check_sat_l(b,P,R) → check_sat_l(b,o,t) →
    Ledger_d(w,i,b,t,P,D,V,H,B,L) →
    (∀ h ∈ H, ∀ X J K, Pick_d(L,h,X,J,K) → Requests_d(w,D,V,X,J,K)) →
    name_sat_l(D,a) → Promised_d(D,V,b,w,P,o,Y,A,H,W,a) →
    ∃ x N, Install_d(w,b,t,P,H,B,S,x) ∧ Matrix.Triple_d(x,R,N,t) ∧ Ensures_d(D,V,a,N)⟫

noncomputable def choiceLaw (φ : UnarySchema 1) : Sentence :=
  ⟨choiceLaw_m φ,choiceLaw_m_freeClosed _⟩

/-- One instance per extra specification, allowing the data
parameter to be an arbitrary name over this prefix. -/
theoremₛ derives_choice (φ : UnarySchema 1) : Derives ZFC (choiceLaw φ) := by
  apply Values.derive_on_countable_grounds
  intro M C enum onto η
  apply (choiceLaw_sat_l (pairing C) C.1 φ η).mpr
  intro w b δ P Y A H W E T Q B i S D V R o t L a
  exact realize_offer C enum onto (φ := φ)

end Guardrail
end InfinitaryCombinatorics.CountableSupport
