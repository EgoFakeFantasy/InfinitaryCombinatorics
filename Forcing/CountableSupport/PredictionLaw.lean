import PredictionForced
import PredictionRow

/-! Object ZFC derivation for arbitrary lengths. The post-block hypothesis is checked at each named iterand, and no preservation assumption is imposed at limits. -/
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
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (mix : Mixed_d pairs w b t P u δ S F G)
    (first : First_d M w κ b t P u S L K)
    (target : Target_d pairs w κ) (legal : Alphabet_d M w A)
    (later : Later_d M w κ b t P u A δ S F G)
    (hd : ent α D F) (hv : ent α V G) (sub : M.MemberSubset κ α)
include onto mix first target legal later hd hv sub

theoremₛ resistance : Resists_d M w κ b t P L D V A := by
  apply through Z mix enum onto target first legal _ hd hv sub
  intro i j hj s ki B R hb hr
  obtain_dep ⟨W,pick,pass⟩ := later i j hj s ki B R hb hr
  exact ⟨W,pick,sound Z (mix.2.2.1.stages _ _ _ hb hr).order pass⟩

theoremₛ result (gen : Generic_d M D V D Ω) (ez : (large).Models ZFC)
    (e₀ : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e₀ a))
    (full : ∀ a y, y ∈ e₀ a ↔ ∃ z, M.mem z a ∧ e₀ z = y)
    (inj : Function.Injective e₀) :
    Victory_d (pairing ez) (e₀ w) (e₀ κ) (e₀ A) := by
  have res := resistance Z enum onto mix first target legal later hd hv sub
  obtain_dep ⟨hw,cp,sys,fs,loaded,_,_,_,_,_,_,_,_,_,fixed₀,along⟩ := mix
  obtain_dep ⟨_,book,_,v,ck,pick⟩ := first
  exact victory Z (sys.stages _ _ _ hd hv) gen ez e₀ chk full inj hw sub
    (fun _ hi => axes Z hw fixed₀ sys fs along loaded hd hv sub cp ck pick hi) book legal res

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Law_d / law_m () in M using I₀ :=
  ⟪∀ w b t P u δ S F G κ L K A, Mixed_d(w,b,t,P,u,δ,S,F,G) →
    First_d(w,κ,b,t,P,u,S,L,K) → Target_d(w,κ) → Alphabet_d(w,A) →
    Later_d(w,κ,b,t,P,u,A,δ,S,F,G) →
    ∀ α D V, entry_sat_l(α,D,F) → entry_sat_l(α,V,G) → κ ⊆ α →
      Resists_d(w,κ,b,t,P,L,D,V,A) ∧
      ∀ a c h, check_sat_l(b,w,a) → check_sat_l(b,κ,c) → check_sat_l(b,A,h) →
      force_all_anchor_sat_l[⟨victory_m (.bound 2) (.bound 1) .newest,
        victory_m_freeClosed _ _ _ rfl rfl rfl⟩] (rowₛ[h,c,a],D,V,D)⟫
end

noncomputable def law : Sentence := ⟨law_m,law_m_freeClosed⟩

omit onto mix first target legal later hd hv sub in
theoremₛ derives_law : Derives ZFC law := by
  apply Values.derive_on_countable_grounds
  intro M Z enum onto η
  apply (law_sat_l (pairing Z) Z.1 η).mpr
  intro w b t P u δ S F G κ L K A mix first target legal later α D V hd hv sub
  refine ⟨resistance Z enum onto mix first target legal later hd hv sub,?_⟩
  intro a c h ca cc ch p hp ne
  have row := mix.2.2.1.stages _ _ _ hd hv
  have z := ZFC.models_zf_l Z
  have name {x r} (h : Check_d M b x r) := check_name_l M (check_range_l M z) row.base h
  let ρ : Env M 3 := ⟨Surface.sp_cons h (Surface.sp_cons c (Surface.sp_cons a Fin.elim0)),fun _ => D⟩
  apply forces_countable_l row.order z enum onto (victory_m (.bound 2) (.bound 1) .newest)
    (victory_m_freeClosed _ _ _ rfl rfl rfl) ρ
    (Fin.cases (name ch) (Fin.cases (name cc) (Fin.cases (name ca) (fun i => Fin.elim0 i)))) hp ne
  intro Ω gen gp ξ val
  have gb := gen.upward p b gp row.base (row.top p hp)
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l row.order z gen gb
  apply (victory_sat_l (pairing ez) ez.1 ξ (.bound 2) (.bound 1) .newest).mpr
  change Victory_d _ (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  have ea : ξ.bound 2 = e w := qval_unique_l (val 2) (chk w a ca)
  have ec : ξ.bound 1 = e κ := qval_unique_l (val 1) (chk κ c cc)
  have eh : ξ.bound 0 = e A := qval_unique_l (val 0) (chk A h ch)
  rw [ea,ec,eh]
  exact result Z enum onto mix first target legal later hd hv sub gen ez e chk full inj

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
