import EDStage

/-! The successor decision and its reading in every prefix generic. The input family is a name, not a family fixed before the iteration. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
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
set_predicate StageLaw_d / stageLaw_m () in M using I₀,hE :=
  ⟪∀ w γ μ θ b δ P o Y A H W E T Q B i S D V R t L k l m a,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isOrdinal_iff(μ) → γ ⊆ μ →
    Kit_d(w,γ,μ,θ,P,o,Y,A,H,W) → Fixed_d(w,b,δ,P,Y,A,H,W,E,T,Q,B) →
    i ∈ δ → Plan_d(S) → Formula.satisfies_isSequenceOfLength_iff(S,i) →
    Terminal_d(w,b,S,i,D,V) → check_sat_l(b,P,R) → check_sat_l(b,o,t) →
    Ledger_d(w,i,b,t,P,D,V,H,B,L) →
    (∀ h ∈ H, ∀ X J K, Pick_d(L,h,X,J,K) → Requests_d(w,D,V,X,J,K)) →
    check_sat_l(b,w,k) → check_sat_l(b,γ,l) → check_sat_l(b,μ,m) →
    Seed_d(D,V,k,l,a) → ∃ x N, Install_d(w,b,t,P,H,B,S,x) ∧
      Matrix.Triple_d(x,R,N,t) ∧ Stage_d(D,V,k,m,R,a,N)⟫

noncomputable def stageLaw : Sentence := ⟨stageLaw_m,stageLaw_m_freeClosed⟩

theoremₛ derives_stage : Derives ZFC stageLaw := by
  apply Values.derive_on_countable_grounds
  intro N C enum surj η
  apply (stageLaw_sat_l (pairing C) C.1 η).mpr
  intro w γ μ θ b δ P o Y A H W E T Q B i S D V R t L k l m a
  exact select_factor C enum surj

theoremₛ read_stage (O : order D V D) (gen : Generic_d M D V D Ω)
    (gb : Ω b) (e : M.Domain → (large).Domain)
    (chk : ∀ v u, Check_d M b v u → Qval_d M D V D Ω u (e v)) (ez : (large).Models ZFC)
    (ck : Check_d M b w k) (cm : Check_d M b μ m) (cp : Check_d M b P R)
    {a₀ q : (large).Domain} (va : Qval_d M D V D Ω a a₀) (vq : Qval_d M D V D Ω N q)
    (stage : Stage_d M D V k m R a N) :
    Realizes_d (pairing ez) (e w) (e μ) (e P) a₀ q := by
  let ξ : Env (large) 5 :=
    ⟨Surface.sp_cons q (Surface.sp_cons a₀ (Surface.sp_cons (e P)
      (Surface.sp_cons (e μ) (Surface.sp_cons (e w) Fin.elim0)))),fun _ => a₀⟩
  have sat := (forcing_closed_truth_l zf O gen
    (realizes_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (realizes_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)
    (⟨Surface.sp_cons N (Surface.sp_cons a (Surface.sp_cons R
      (Surface.sp_cons m (Surface.sp_cons k Fin.elim0)))),fun _ => D⟩ : Env M 5)
    ξ (Fin.cases vq (Fin.cases va (Fin.cases (chk _ _ cp) (Fin.cases (chk _ _ cm)
      (Fin.cases (chk _ _ ck) (fun j => Fin.elim0 j))))))).mp
        ⟨b,gb,stage.2 b (gen.proper b gb).1 (gen.proper b gb).2⟩
  exact (realizes_sat_l (pairing ez) ez.1 ξ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mp sat

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
