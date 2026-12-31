import EscapeRead
import PredictionRead

/-! From partial decisions to total Baire reals. At a regular length the cutoffs for the individual input digits have a common upper bound. -/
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
set_predicate Beats_d / beats_m (w g k v) in M :=
  ⟪∃ n ∈ w, k ∈ n ∧ ∃ x ∈ w, entry_sat_l(n,x,v) ∧ ∃ y, entry_sat_l(n,y,g) ∧ x ∉ y⟫

set_predicate Sweeps_d / sweeps_m (w κ A f) in M :=
  ⟪∀ d ∈ w, ∀ k ∈ w, ∀ g, Opponent_d(w,A,d,k,g) →
    ∃ a ∈ κ, ∀ i ∈ κ, a ∈ i → ∀ v, entry_sat_l(i,v,f) → Beats_d(w,g,k,v)⟫
end

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Victory_d / victory_m (w κ A) in M using I₀ :=
  ⟪∃ f, BaireRows_d(w,κ,f) ∧ Sweeps_d(w,κ,A,f)⟫

variable (row : Row_stage_d M α D V b)
    (gen : Generic_d M D V D Ω) (ez : (large).Models ZFC)
    (e₀ : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e₀ a))
    (full : ∀ a y, y ∈ e₀ a ↔ ∃ z, M.mem z a ∧ e₀ z = y)
    (inj : Function.Injective e₀)
include row gen ez chk full inj

theoremₛ victory (hw : M.IsOmega w) (sub : M.MemberSubset κ α)
    (axes : ∀ i, M.mem i κ → Axis pairs i b t P K D V)
    (book : Matrix.Free_d M w P K L) (legal : Alphabet_d M w A)
    (res : Resists_d M w κ b t P L D V A) :
    Victory_d (pairing ez) (e₀ w) (e₀ κ) (e₀ A) := by
  obtain_dep ⟨S,nf⟩ := coordinate_name Z row.base α P t
  obtain_dep ⟨H₀,vf⟩ := name_value_l (R := V) (z := D) (U := Ω) nf.1
  have win := resist_at Z row gen ez e₀ chk full inj nf vf sub legal res
  obtain_dep ⟨f,bf,read⟩ := witnesses Z row gen ez e₀ chk full inj hw sub axes book
  refine ⟨f,bf,fun d hd k hk g opp => ?_⟩
  obtain_dep ⟨a,ha,tail⟩ := win d hd k hk g opp
  refine ⟨a,ha,fun i hi ai v iv => ?_⟩
  obtain_dep ⟨n,hn,kn,x,hx,digit,y,ny,out⟩ := tail i hi ai
  obtain ⟨u,hu,rfl⟩ := (full κ i).mp hi
  obtain ⟨l,hl,rfl⟩ := (full w n).mp hn
  obtain ⟨m,hm,rfl⟩ := (full w x).mp hx
  obtain_dep ⟨p,gp,say⟩ := (digit_iff Z row gen ez e₀ chk full inj nf vf (sub u hu)).mp digit
  exact ⟨e₀ l,hn,kn,e₀ m,hx,read u hu v iv p gp l hl m hm say,y,ny,out⟩

omit row gen ez chk full inj in
theoremₛ tail (target : Target_d pairs w κ) (sweep : Sweeps_d M w κ A f)
    (hd : M.mem d w) (opp : ∀ k, M.mem k w → Opponent_d M w A d k g) :
    ∃ a, M.mem a κ ∧ ∀ i, M.mem i κ → M.mem a i →
      ∀ v, ent i v f → ∀ k, M.mem k w → Beats_d M w g k v := by
  obtainₛ X,un := ⟪κ ∪ w⟫
  obtainₛ T,_r,edge := ⟪k, a ∈ X | ∀ i ∈ κ, a ∈ i → ∀ v, entry_sat_l(i,v,f) → Beats_d(w,g,k,v)⟫ using pairs
  have some k (hk : M.mem k w) : ∃ a, M.mem a κ ∧ ent k a T := by
    obtain_dep ⟨a,ha,good⟩ := sweep d hd k hk g (opp k hk)
    exact ⟨a,ha,(edge _ _).mpr ⟨(un k).mpr (.inr hk),(un a).mpr (.inl ha),good⟩⟩
  let ρ := (Definable.nilEnv w).push T
  let φ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  have rel k a : φ.denote ρ k a ↔ ent k a T :=
    readₛ entry_sat_l M Z.1 ((ρ.push k).push a) (.bound 1) .newest (.bound 2)
  obtain_dep ⟨u,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := κ) (by
    intro k hk
    obtain_dep ⟨a,ha,h⟩ := some k hk
    exact ⟨a,ha,(rel k a).mpr h⟩)
  obtain_dep ⟨a,ha,bound⟩ := bound_range Z target.1 target.2 (reflexive_size Z w) fn
  refine ⟨a,ha,fun i hi ai v iv k hk => ?_⟩
  obtain_dep ⟨c,_,kc⟩ := fn.2.2 k hk
  exact ((edge k c).mp ((rel k c).mp (law k c kc))).2.2 i hi
    ((target.1.1.1.mem hi).transitive a ai c (bound k c kc)) v iv

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
