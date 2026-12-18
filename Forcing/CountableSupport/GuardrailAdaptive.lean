import GuardrailContinuation

/-! Object-ZFC iteration theorem for a definable, possibly non-unique rule on histories. The same dense set works for every eligible κ. -/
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
variable (I₀ : kpair_convention_l.Interpretation M) (hE : Extensional M) (ψ₀ : BinarySchema 1) in
set_predicate AdaptiveLaw_d / adaptiveLaw_m () in M using I₀,hE,ψ₀ :=
  ⟪∀ w b γ δ P Y A H W, Formula.satisfies_isOmega_iff(w) → (∀ x, ¬ x ∈ b) →
    Formula.satisfies_isOrdinal_iff(γ) → Formula.satisfies_isSuccessor_iff(δ,γ) →
    Formula.satisfies_isFunctionFromTo_iff(A,P,Y) → Family_d(w,δ,Y,H) →
    Selector_d(w,H,P,Y,A,W) →
    (∃ E T Q B, Fixed_d(w,b,δ,P,Y,A,H,W,E,T,Q,B)) ∧
    ∀ E T Q B t a, Fixed_d(w,b,δ,P,Y,A,H,W,E,T,Q,B) →
    Continue_d(w,b,t,P,H,B,a,γ) → ∃ S F G,
      Constructed_d(w,b,t,P,H,B,a,γ,δ,E,T,Q,S,F,G) ∧
      ∀ α D V, entry_sat_l(α,D,F) → entry_sat_l(α,V,G) →
      ∃ U, Visible_d(b,t,E,D,V,U) ∧ dense_set_sat_l(D,V,D,U) ∧
        Limits_d(w,D,V,U,H,T,Q) ∧ ∀ κ μ, Target_d(w,κ) →
        Formula.satisfies_isInfiniteCardinal_iff(w,μ) → μ ∈ κ →
        Formula.satisfies_cardinalLessOrEqual_iff(Y,μ) → Knaster_d(w,κ,D,V,U)⟫

noncomputable def adaptiveLaw (ψ₀ : BinarySchema 1) : Sentence :=
  ⟨adaptiveLaw_m ψ₀,adaptiveLaw_m_freeClosed _⟩

theoremₛ derives_adaptive (ψ₀ : BinarySchema 1) : Derives ZFC (adaptiveLaw ψ₀) := by
  apply Values.derive_on_countable_grounds
  intro M C _ _ η
  apply (adaptiveLaw_sat_l (pairing C) C.1 ψ₀ η).mpr
  intro w b γ δ P Y A H W hw empty og succ color family sel
  refine ⟨fixed C b color family sel,?_⟩
  intro E T Q B t a tables local'
  obtain_dep ⟨S,F,G,done⟩ := finish C hw empty og succ tables local'
  obtain ⟨_,_,rows,⟨U,_,paint,tint'⟩,_⟩ := tables
  have it := done.2.1
  have along := done.2.2.2.2.2
  refine ⟨S,F,G,done,?_⟩
  intro α D V hd hv
  obtain_dep ⟨X,vis⟩ := visible C b t E D V
  exact ⟨X,vis,row_dense C hw it.1 it.2.1 rows tint' family along hd hv vis,
    row_limits C hw it.1 it.2.1 rows tint' along hd hv vis,
    fun _ _ => row_knaster C hw it.1 it.2.1 rows tint' family along hd hv vis paint⟩


end Guardrail
end InfinitaryCombinatorics.CountableSupport
