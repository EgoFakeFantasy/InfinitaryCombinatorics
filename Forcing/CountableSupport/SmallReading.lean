import SmallOffer

/-! Read both the local existence assertion and the selected order in the same intermediate extension. -/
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
variable (M : Structure.{u}) (ψ₀ : BinarySchema 1)
set_predicate Input_d / input_m (D V k m a) in M using ψ₀ :=
  ⟪name_sat_l(D,a) ∧
    force_all_anchor_sat_l[⟨candidate_m ψ₀ (.bound 2) (.bound 1) .newest,
      candidate_m_freeClosed ψ₀ _ _ _ rfl rfl rfl⟩] (rowₛ[a,m,k],D,V,D)⟫
set_predicate Stage_d / stage_m (D V k m R t y a N) in M using ψ₀ :=
  ⟪name_sat_l(D,N) ∧
    force_all_anchor_sat_l[⟨solution_m ψ₀ (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest,
      solution_m_freeClosed ψ₀ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl⟩] (rowₛ[N,a,y,t,R,m,k],D,V,D)⟫
end

variable {ψ₀ : BinarySchema 1} (O : order D V D) (gen : Generic_d M D V D Ω)
    (gb : Ω b) (e : M.Domain → (large).Domain)
    (chk : ∀ v u, Check_d M b v u → Qval_d M D V D Ω u (e v)) (ez : (large).Models ZFC)
    (ck : Check_d M b w k) (cm : Check_d M b θ m)
include O gen gb chk ck cm

theoremₛ read_input {a₀ : (large).Domain} (va : Qval_d M D V D Ω a a₀)
    (input : Input_d M ψ₀ D V k m a) :
    Candidate_d (pairing ez) ψ₀ (e w) (e θ) a₀ := by
  let ξ : Env (large) 3 :=
    ⟨Surface.sp_cons a₀ (Surface.sp_cons (e θ) (Surface.sp_cons (e w) Fin.elim0)),fun _ => a₀⟩
  have sat := (forcing_closed_truth_l zf O gen (candidate_m ψ₀ (.bound 2) (.bound 1) .newest)
    (candidate_m_freeClosed ψ₀ _ _ _ rfl rfl rfl)
    (⟨Surface.sp_cons a (Surface.sp_cons m (Surface.sp_cons k Fin.elim0)),fun _ => D⟩ : Env M 3)
    ξ (Fin.cases va (Fin.cases (chk _ _ cm) (Fin.cases (chk _ _ ck)
      (fun j => Fin.elim0 j))))).mp ⟨b,gb,input.2 b (gen.proper b gb).1 (gen.proper b gb).2⟩
  exact (candidate_sat_l (pairing ez) ψ₀ ez.1 ξ (.bound 2) (.bound 1) .newest).mp sat

theoremₛ read_stage (cp : Check_d M b P R) (ct : Check_d M b o t) (cy : Check_d M b A y)
    {a₀ q : (large).Domain} (va : Qval_d M D V D Ω a a₀) (vq : Qval_d M D V D Ω N q)
    (stage : Stage_d M ψ₀ D V k m R t y a N) :
    Solution_d (pairing ez) ψ₀ (e w) (e θ) (e P) (e o) (e A) a₀ q := by
  let ξ : Env (large) 7 := ⟨Surface.sp_cons q (Surface.sp_cons a₀ (Surface.sp_cons (e A)
    (Surface.sp_cons (e o) (Surface.sp_cons (e P) (Surface.sp_cons (e θ)
    (Surface.sp_cons (e w) Fin.elim0)))))),fun _ => a₀⟩
  have sat := (forcing_closed_truth_l zf O gen
    (solution_m ψ₀ (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (solution_m_freeClosed ψ₀ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl)
    (⟨Surface.sp_cons N (Surface.sp_cons a (Surface.sp_cons y
    (Surface.sp_cons t (Surface.sp_cons R (Surface.sp_cons m
    (Surface.sp_cons k Fin.elim0)))))),fun _ => D⟩ : Env M 7)
    ξ (Fin.cases vq (Fin.cases va (Fin.cases (chk _ _ cy)
    (Fin.cases (chk _ _ ct) (Fin.cases (chk _ _ cp) (Fin.cases (chk _ _ cm)
    (Fin.cases (chk _ _ ck) (fun j => Fin.elim0 j))))))))).mp
      ⟨b,gb,stage.2 b (gen.proper b gb).1 (gen.proper b gb).2⟩
  exact (solution_sat_l (pairing ez) ψ₀ ez.1 ξ
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mp sat

end Guardrail.Small
end InfinitaryCombinatorics.CountableSupport
