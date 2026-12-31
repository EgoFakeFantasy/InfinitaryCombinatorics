import PredictionSuccessor

/-! Internalize the response condition on the actual order name, in both directions. -/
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
section
variable (M : Structure.{u})
set_predicate Forced_d / forced_m (w κ b A P D V W) in M :=
  ⟪∃ a c h u, check_sat_l(b,w,a) ∧ check_sat_l(b,κ,c) ∧ check_sat_l(b,A,h) ∧
    check_sat_l(b,P,u) ∧ name_sat_l(D,W) ∧
    force_all_anchor_sat_l[⟨good_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest,
      good_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩] (rowₛ[W,u,h,c,a],D,V,D)⟫

set_predicate Later_d / later_m (w κ b t P u A δ S F G) in M :=
  ⟪∀ i j, j ∈ δ → Formula.satisfies_isSuccessor_iff(j,i) → κ ⊆ i →
    ∀ D V, entry_sat_l(i,D,F) → entry_sat_l(i,V,G) →
      ∃ W, Pick_d(S,i,u,W,t) ∧ Forced_d(w,κ,b,A,P,D,V,W)⟫
end

theoremₛ sound (O : order D V D) (forced : Forced_d M w κ b A P D V W) :
    Sound Z w κ b A P D V W := by
  intro Ω gen gb e chk _ _ q vq
  obtain_dep ⟨a,c,h,u,ca,cc,ch,cu,_,law⟩ := forced
  let ξ : Env (large) 5 := ⟨Surface.sp_cons q (Surface.sp_cons (e P)
    (Surface.sp_cons (e A) (Surface.sp_cons (e κ) (Surface.sp_cons (e w) Fin.elim0)))),fun _ => q⟩
  have sat := (forcing_closed_truth_l zf O gen
    (good_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (good_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)
    (⟨Surface.sp_cons W (Surface.sp_cons u (Surface.sp_cons h
      (Surface.sp_cons c (Surface.sp_cons a Fin.elim0)))),fun _ => D⟩ : Env M 5)
    ξ (Fin.cases vq (Fin.cases (chk _ _ cu) (Fin.cases (chk _ _ ch) (Fin.cases (chk _ _ cc)
      (Fin.cases (chk _ _ ca) (fun j => Fin.elim0 j))))))).mp
      ⟨b,gb,law b (gen.proper b gb).1 (gen.proper b gb).2⟩
  exact (good_sat_l (large) (preserves_zfc_l O Z gen).1 ξ
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mp sat

theoremₛ force (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M i D V b) (nw : Name_d M D W) (pass : Sound Z w κ b A P D V W) :
    Forced_d M w κ b A P D V W := by
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf row.base w
  obtain_dep ⟨c,cc,nc,_⟩ := zf_check_l M zf row.base κ
  obtain_dep ⟨h,ch,nh,_⟩ := zf_check_l M zf row.base A
  obtain_dep ⟨u,cu,nu,_⟩ := zf_check_l M zf row.base P
  refine ⟨a,c,h,u,ca,cc,ch,cu,nw,fun p hp ne => ?_⟩
  let ρ : Env M 5 := ⟨Surface.sp_cons W (Surface.sp_cons u (Surface.sp_cons h
      (Surface.sp_cons c (Surface.sp_cons a Fin.elim0)))),fun _ => D⟩
  apply forces_countable_l row.order zf enum onto
    (good_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (good_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) ρ
    (Fin.cases nw (Fin.cases nu (Fin.cases nh (Fin.cases nc
      (Fin.cases na (fun j => Fin.elim0 j)))))) hp ne
  intro Ω gen gp ξ val
  have gb := gen.upward p b gp row.base (row.top _ hp)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l row.order zf gen gb
  apply (good_sat_l (large) (preserves_zfc_l row.order Z gen).1 ξ
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mpr
  change Good_d (large) (ξ.bound 4) (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  have ea : ξ.bound 4 = e w := qval_unique_l (val 4) (chk w a ca)
  have ec : ξ.bound 3 = e κ := qval_unique_l (val 3) (chk κ c cc)
  have eh : ξ.bound 2 = e A := qval_unique_l (val 2) (chk A h ch)
  have eu : ξ.bound 1 = e P := qval_unique_l (val 1) (chk P u cu)
  rw [ea,ec,eh,eu]
  exact pass Ω gen gb e chk full inj _ (val 0)

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
