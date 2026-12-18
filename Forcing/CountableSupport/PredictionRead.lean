import PredictionValue

/-! Read the ground invariant in the actual extension. An opponent may be an arbitrary new sequence of old legal sets. -/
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
set_predicate Opponent_d / opponent_m (w A d k g) in M :=
  ⟪∀ n ∈ w, k ∈ n → ∃ y, Bounding.mark_sat_l(A,d,n,y) ∧ entry_sat_l(n,y,g)⟫

set_predicate ResistsAt_d / resistsAt_m (w κ A L H) in M :=
  ⟪∀ d ∈ w, ∀ k ∈ w, ∀ g, Opponent_d(w,A,d,k,g) →
    ∃ a ∈ κ, ∀ i ∈ κ, a ∈ i → ∃ n ∈ w, k ∈ n ∧
      ∃ x ∈ w, Matrix.ReadDigit_d(L,H,i,n,x) ∧ ∃ y, entry_sat_l(n,y,g) ∧ x ∉ y⟫
end

variable (row : Row_stage_d M α D V b)
    (gen : Generic_d M D V D Ω) (ez : (large).Models ZFC)
    (e₀ : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e₀ a))
    (full : ∀ a y, y ∈ e₀ a ↔ ∃ z, M.mem z a ∧ e₀ z = y)
    (inj : Function.Injective e₀)
include row gen ez chk full inj
variable (nf : CoordinateName_d M α P b t D f) {H₀ : (large).Domain}
    (vf : Qval_d M D V D Ω f H₀)
include nf vf

theoremₛ digit_iff (hi : M.mem i α) :
    ReadDigit_d (large) (e₀ L) H₀ (e₀ i) (e₀ n) (e₀ x) ↔
      ∃ p, Ω p ∧ says b t P L D V i n x p := by
  have value := coordinate_value Z row gen e₀ chk full nf vf
  constructor
  · rintro ⟨a,ia,word'⟩
    obtain_dep ⟨j,_,eq,z,⟨hz,p,single,gp⟩,rfl⟩ := (value _ _).mp ia
    have ji := inj eq
    subst j
    have hp := (gen.proper _ gp).1
    exact ⟨p,gp,z,hz,(image_letter Z ez e₀ inj full).mp word',p,hp,single,row.order.refl _ hp⟩
  rintro ⟨p,gp,z,hz,word',u,hu,tag,pu⟩
  exact ⟨e₀ z,(value _ _).mpr ⟨i,hi,rfl,z,⟨hz,u,tag,gen.upward p u gp hu pu⟩,rfl⟩,
    (image_letter Z ez e₀ inj full).mpr word'⟩

theoremₛ resist_at (sub : M.MemberSubset κ α) (legal : Alphabet_d M w A)
    (res : Resists_d M w κ b t P L D V A) :
    ResistsAt_d (large) (e₀ w) (e₀ κ) (e₀ A) (e₀ L) H₀ := by
  intro d' hd' k' hk' g opp
  obtain ⟨d,hd,rfl⟩ := (full w d').mp hd'
  obtain ⟨k,hk,rfl⟩ := (full w k').mp hk'
  obtain_dep ⟨s,_,val⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := Ω) g
  obtain_dep ⟨a,ha,tail⟩ := uniform Z row.order legal res hd hk s
  have mem {x y} : (large).mem (e₀ x) (e₀ y) ↔ M.mem x y := image_member_l e₀ inj full
  refine ⟨e₀ a,mem.mpr ha,fun j hj aj => ?_⟩
  obtain ⟨i,hi,rfl⟩ := (full κ j).mp hj
  let ρ := ((((((((((((Definable.nilEnv w).push w).push b).push t).push P).push L).push D).push V).push A).push d).push s).push k).push i
  let φ : UnarySchema 12 := {
    code := closedₛ hit_m (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel q : φ.denote ρ q ↔ Hit_d M w b t P L D V A d s k i q :=
    readₛ hit_sat_l M Z.1 (ρ.push q) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q,gq,good⟩ := Mathias.meet Z gen φ ρ (by
    intro p hp
    obtain_dep ⟨q,hq,qp,hit⟩ := tail i hi (mem.mp aj) p hp
    exact ⟨q,hq,qp,(rel q).mpr hit⟩)
  obtain_dep ⟨n,hn,kn,x,hx,say,y,guess,out⟩ := (rel q).mp good
  have ny := guess_value Z row gen ez e₀ chk full inj val (opp (e₀ n) (mem.mpr hn) (mem.mpr kn)) gq guess
  exact ⟨e₀ n,mem.mpr hn,mem.mpr kn,e₀ x,mem.mpr hx,
    (digit_iff Z row gen ez e₀ chk full inj nf vf (sub i hi)).mpr ⟨q,gq,say⟩,e₀ y,ny,
    fun h => out (mem.mp h)⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
