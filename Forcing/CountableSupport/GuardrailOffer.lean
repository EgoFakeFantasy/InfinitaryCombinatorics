import GuardrailChoice

/-! A local solvability hypothesis over the full prefix extension. -/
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
/-- Offered inside a prefix extension, with one arbitrary
parameter a, for instance a new family to be dominated. -/
set_predicate Offers_d / offers_m (w P o Y A H W a) in M using I₀,hE,φ :=
  ⟪∀ F, Available_d(w,H,F) → ∃ q, preord_sat_l(P,q) ∧ top_sat_l(P,q,o) ∧ ccc_sat_l(w,P,q,P) ∧
    Handles_d(w,P,q,Y,A,H,W,F) ∧ pred_anchor_l(rowₛ[a],q,a)⟫

variable (hE : Extensional M) (φ : UnarySchema 1) in
set_predicate Promised_d / promised_m (D V b w P o Y A H W a) in M using hE,φ :=
  ⟪∃ k p r y u h z, check_sat_l(b,w,k) ∧ check_sat_l(b,P,p) ∧ check_sat_l(b,o,r) ∧
    check_sat_l(b,Y,y) ∧ check_sat_l(b,A,u) ∧ check_sat_l(b,H,h) ∧ check_sat_l(b,W,z) ∧
    force_all_anchor_sat_l[⟨offers_m φ (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest,
      offers_m_freeClosed φ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl⟩]
      (rowₛ[a,z,h,u,y,r,p,k],D,V,D)⟫

theoremₛ offer {φ : UnarySchema 1} (O : order D V D) (gen : Generic_d M D V D Ω)
    (gb : Ω b) (e₀ : M.Domain → (large).Domain)
    (chk : ∀ v u, Check_d M b v u → Qval_d M D V D Ω u (e₀ v)) (ez : (large).Models ZFC)
    {a₀ : (large).Domain} (va : Qval_d M D V D Ω a a₀)
    (force : Promised_d (M := M) φ D V b w P o Y A H W a) :
    Offers_d (pairing ez) φ (e₀ w) (e₀ P) (e₀ o) (e₀ Y) (e₀ A) (e₀ H) (e₀ W) a₀ := by
  obtain_dep ⟨k,p,r,y,u,h,z,cw,cp,co,cy,ca,ch,cz,f⟩ := force
  let ξ : Env (large) 8 := ⟨Surface.sp_cons a₀ (Surface.sp_cons (e₀ W) (Surface.sp_cons (e₀ H)
    (Surface.sp_cons (e₀ A) (Surface.sp_cons (e₀ Y) (Surface.sp_cons (e₀ o)
    (Surface.sp_cons (e₀ P) (Surface.sp_cons (e₀ w) Fin.elim0))))))),fun _ => a₀⟩
  have sat := (forcing_closed_truth_l zf O gen
    (offers_m φ (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (offers_m_freeClosed φ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl)
    (⟨Surface.sp_cons a (Surface.sp_cons z (Surface.sp_cons h (Surface.sp_cons u
        (Surface.sp_cons y (Surface.sp_cons r (Surface.sp_cons p (Surface.sp_cons k Fin.elim0))))))),
      fun _ => D⟩ : Env M 8) ξ
    (Fin.cases va (Fin.cases (chk _ _ cz) (Fin.cases (chk _ _ ch)
      (Fin.cases (chk _ _ ca) (Fin.cases (chk _ _ cy) (Fin.cases (chk _ _ co)
      (Fin.cases (chk _ _ cp) (Fin.cases (chk _ _ cw) (fun j => Fin.elim0 j)))))))))).mp ⟨b,gb,f b (gen.proper b gb).1 (gen.proper b gb).2⟩
  exact (offers_sat_l (pairing ez) ez.1 φ ξ
    (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mp sat

end Guardrail
end InfinitaryCombinatorics.CountableSupport
