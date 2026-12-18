import GuardrailInstall
import SubmatrixChoiceName

/-! Conjoin any formula about a proposed iterand with all preservation requirements before using the maximum principle. -/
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
variable (I₀ : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {n : Nat} (ψ : UnarySchema n) in
set_predicate Demand_d / demand_m (ρ:assign[n] w P o Y A H W L G Q) in M using I₀,hE,ψ :=
  ⟪Respects_d(w,P,Q,o,Y,A,H,W,L,G) ∧ pred_sat_l(ρ,Q)⟫

variable {n₀ : Nat}

noncomputable def demand (ψ : UnarySchema n₀) : UnarySchema (n₀+9) := {
  code := closedₛ[demand_m_freeClosed ψ _ _ _ _ _ _ _ _ _ _ _
    (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    demand_m ψ (fun i => .bound ⟨i.val+10,by omega⟩)
      (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

noncomputable def expand (ξ₀ : Env M n₀) (w P o Y A H W L G : M.Domain) : Env M (n₀+9) :=
  ((((((((ξ₀.push w).push P).push o).push Y).push A).push H).push W).push L).push G

noncomputable def strip (ξ₀ : Env M (n₀+9)) : Env M n₀ :=
  ⟨fun i => ξ₀.bound ⟨i.val+9,by omega⟩,ξ₀.free⟩

include Z in
theoremₛ demand_iff (ψ : UnarySchema n₀) (ξ₀ : Env M (n₀+9)) (Q : M.Domain) :
    (demand ψ).denote ξ₀ Q ↔ Respects_d pairs (ξ₀.bound 8) (ξ₀.bound 7) Q (ξ₀.bound 6)
      (ξ₀.bound 5) (ξ₀.bound 4) (ξ₀.bound 3) (ξ₀.bound 2) (ξ₀.bound 1) (ξ₀.bound 0) ∧
        ψ.denote (strip ξ₀) Q := by
  simp only [demand,schema_eval,demand_sat_l pairs Z.1,Demand_d]
  exact Iff.rfl

include Z in
theoremₛ expanded (ψ : UnarySchema n₀) (ξ₀ : Env M n₀) :
    (demand ψ).denote (expand ξ₀ w P o Y A H W L G) Q ↔
    Respects_d pairs w P Q o Y A H W L G ∧ ψ.denote ξ₀ Q :=
  demand_iff Z ψ _ Q

end Guardrail
end InfinitaryCombinatorics.CountableSupport
