import SmallLetters
import SmallChecked

/-! A single Cohen coding and a single letter book work at every eligible stage, even above prefixes with different ultrafilter banks. -/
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
variable (I₀ : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate CohenLaw_d / cohenLaw_m () in M using I₀,hE :=
  ⟪∀ w γ μ θ P o Y A H W, Formula.satisfies_isOmega_iff(w) → w ⊆ θ →
    Kit_d(w,γ,μ,θ,P,o,Y,A,H,W) →
    ∃ X K u f J C, cohen_sat_l(w,X,K) ∧ top_sat_l(X,K,u) ∧
      Coded_d(P,J,o,A,X,K,u,f) ∧ Matrix.Free_d(w,P,J,C) ∧
      (∃ U, dense_set_sat_l(P,J,P,U) ∧ Formula.satisfies_cardinalLessOrEqual_iff(U,w)) ∧
      ∀ b δ E T Q B i S D V R t L N x, Fixed_d(w,b,δ,P,Y,A,H,W,E,T,Q,B) →
        i ∈ δ → Formula.satisfies_isSequenceOfLength_iff(S,i) →
        Terminal_d(w,b,S,i,D,V) → check_sat_l(b,P,R) → check_sat_l(b,o,t) →
        Ledger_d(w,i,b,t,P,D,V,H,B,L) →
        (∀ h ∈ H, ∀ Z' R' S', Pick_d(L,h,Z',R',S') → Requests_d(w,D,V,Z',R',S')) →
        check_sat_l(b,J,N) → Matrix.Triple_d(x,R,N,t) → Install_d(w,b,t,P,H,B,S,x)⟫

noncomputable def cohenLaw : Sentence := ⟨cohenLaw_m,cohenLaw_m_freeClosed⟩

theoremₛ derives_cohen : Derives ZFC cohenLaw := by
  apply Values.derive_on_countable_grounds
  intro M C enum onto η
  apply (cohenLaw_sat_l (pairing C) C.1 η).mpr
  intro w γ μ θ P o Y A H W hw big kit
  obtain_dep ⟨X,K,u,f,J,E,spec,pre,top',pr,free⟩ := cohen C hw big kit
  have sz := cohen_countable C hw spec
  obtain_dep ⟨U,du,small'⟩ := dense C pr pre
  refine ⟨X,K,u,f,J,E,spec,top',pr,free,⟨U,du,compose_size C small' sz⟩,?_⟩
  intro b δ E T Q B i S D V R t L N x fixed₀ hi seq term cp ct debts req
  exact checked C enum onto hw fixed₀ hi seq term cp ct debts req pr pre top'
    (countable_linked C pre sz)

end Guardrail.Small
end InfinitaryCombinatorics.CountableSupport
