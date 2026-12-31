import SmallCentered
import SmallHandles

/-! A formula can specify a new small order from an arbitrary parameter. The coded order retains a witness to the original specification. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Small
open Eventual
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
section
variable (I₀ : kpair_convention_l.Interpretation M) (ψ₀ : BinarySchema 1)

set_predicate Factor_d / factor_m (w θ a X V t) in M using I₀,ψ₀ :=
  ⟪preord_sat_l(X,V) ∧ top_sat_l(X,V,t) ∧ ccc_sat_l(w,X,V,X) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(X,θ) ∧
    ∃ u, Matrix.Triple_d(u,X,V,t) ∧ FormulaAt_d(w,a,u)⟫

set_predicate Candidate_d / candidate_m (w θ a) in M using I₀,ψ₀ :=
  ⟪∃ X V t, Factor_d(w,θ,a,X,V,t)⟫

set_predicate Solution_d / solution_m (w θ P o A a Q) in M using I₀,ψ₀ :=
  ⟪∃ X V t f, Factor_d(w,θ,a,X,V,t) ∧ Coded_d(P,Q,o,A,X,V,t,f) ∧
    (∃ E, dense_set_sat_l(P,Q,P,E) ∧ Formula.satisfies_cardinalLessOrEqual_iff(E,X)) ∧
    (Centered.Sigma_d(w,X,V) → Centered.Sigma_d(w,P,Q))⟫
end

theoremₛ solution (hw : M.IsOmega w) (kit : Kit_d pairs w γ μ θ P o Y A H W)
    (filters : Available_d pairs w H F) {ψ₀ : BinarySchema 1}
    (input : Candidate_d pairs ψ₀ w θ a) :
    ∃ Q, Preord_d M P Q ∧ Top_d (M := M) P Q o ∧ Ccc_d M pairs w P Q P ∧
      Handles_d pairs w P Q Y A H W F ∧ Solution_d pairs ψ₀ w θ P o A a Q := by
  obtain_dep ⟨X,V,t,spec⟩ := input
  obtain_dep ⟨Q,pr,to',cq,ok,⟨f,h⟩,size⟩ :=
    realize Z hw kit filters spec.2.2.2.1 spec.1 spec.2.1 spec.2.2.1
  exact ⟨Q,pr,to',cq,ok,X,V,t,f,spec,h,size,centered Z h hw⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Law_d / law_m () in M using I₀ :=
  ⟪∀ w γ μ θ P o Y A H W F X V t, Formula.satisfies_isOmega_iff(w) →
    Kit_d(w,γ,μ,θ,P,o,Y,A,H,W) → Available_d(w,H,F) →
    Formula.satisfies_cardinalLessOrEqual_iff(X,θ) →
    preord_sat_l(X,V) → top_sat_l(X,V,t) → ccc_sat_l(w,X,V,X) →
    ∃ Q, preord_sat_l(P,Q) ∧ top_sat_l(P,Q,o) ∧ ccc_sat_l(w,P,Q,P) ∧
      Handles_d(w,P,Q,Y,A,H,W,F) ∧
      (∃ f, Coded_d(P,Q,o,A,X,V,t,f)) ∧
      (∃ E, dense_set_sat_l(P,Q,P,E) ∧ Formula.satisfies_cardinalLessOrEqual_iff(E,X)) ∧
      (Centered.Sigma_d(w,X,V) → Centered.Sigma_d(w,P,Q))⟫

noncomputable def law : Sentence := ⟨law_m,law_m_freeClosed⟩

theoremₛ derives_law : Derives ZFC law := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  apply (law_sat_l (pairing C) C.1 η).mpr
  intro w γ μ θ P o Y A H W F X V t hw kit filters size pre top' cc
  obtain_dep ⟨Q,pr,tp,cq,ok,⟨f,h⟩,small'⟩ := realize C hw kit filters size pre top' cc
  exact ⟨Q,pr,tp,cq,ok,⟨f,h⟩,small',centered C h hw⟩

end Guardrail.Small
end InfinitaryCombinatorics.CountableSupport
