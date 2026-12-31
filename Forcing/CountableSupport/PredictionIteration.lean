import PredictionSuccessor
import PredictionLimit

/-! Induct on the internal row ordinal. Only stages on or after the initial block must satisfy the local response theorem. -/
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
variable (M : Structure.{u}) in
set_predicate Holds_d / holds_m (w κ b t P L F G A i) in M :=
  ⟪κ ⊆ i → ∀ D V, entry_sat_l(i,D,F) → entry_sat_l(i,V,G) → Resists_d(w,κ,b,t,P,L,D,V,A)⟫

def Stages (w κ b t P A δ F G : M.Domain) : Prop :=
  ∀ i j, M.mem j δ → M.SuccessorOf j i → M.MemberSubset κ i →
    ∀ D V B R, ent i D F → ent i V G → ent j B F → ent j R G →
      ∃ W, Extension pairs i j b t P D V B R W ∧ Sound Z w κ b A P D V W

theoremₛ iteration (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (target : Target_d pairs w κ) (legal : Alphabet_d M w A)
    (sys : Row_system_d pairs δ F G b) (fs : Row_system_supp_d pairs false w F)
    (cc : AllCCC_d pairs w F G) (start : Holds_d M w κ b t P L F G A κ)
    (step : Stages Z w κ b t P A δ F G) (hg : M.mem γ δ) :
    Holds_d M w κ b t P L F G A γ := by
  let ρ := (((((((((Definable.nilEnv w).push w).push κ).push b).push t).push P).push L).push F).push G).push A
  let φ : UnarySchema 9 := {
    code := closedₛ holds_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i : φ.denote ρ i ↔ Holds_d M w κ b t P L F G A i :=
    readₛ holds_sat_l M Z.1 (ρ.push i) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have og := sys.conditions.1.mem hg
  apply (rel γ).mp
  apply og.inductionWithin (φ.denote ρ)
  · obtain_dep ⟨C,sep⟩ := ZF.separation_exists_d zf φ.neg ρ γ
    exact ⟨C,fun i => by simpa only [schema_eval,UnarySchema.neg,Formula.satisfies_neg_iff] using sep i⟩
  intro j oj le ih
  have jd : M.mem j δ := le.elim (fun eq => eq.symm ▸ hg)
    (fun h => sys.conditions.1.transitive γ hg j h)
  have prev i (hi : M.mem i j) := (rel i).mp (ih i hi)
  apply (rel j).mpr
  intro sub B R hb hr
  rcases KP.ordinal_trichotomy_l kp target.1.1.1 oj with eq | kj | jk
  · subst j
    exact start sub B R hb hr
  · rcases oj.classify Z.1 with nil | ⟨i,_,succ⟩ | lim
    · exact (nil _ kj).elim
    · have ki : M.MemberSubset κ i := by
        rcases (succ κ).mp kj with h | e
        · exact (oj.mem succ.predecessor_mem).transitive.memberSubset h
        exact fun x hx => (e x).mp hx
      obtain_dep ⟨D,V,hd,hv⟩ := prefix_rows Z sys hb succ.predecessor_mem
      obtain_dep ⟨W,ext,pass⟩ := step i j jd succ ki D V B R hd hv hb hr
      exact successor Z ext enum onto target (cc i D V hd hv) ki legal
        (prev i succ.predecessor_mem ki D V hd hv) pass
    exact limit Z hw sys fs lim hb hr target kj (cc j B R hb hr) prev
  exact (KP.mem_irrefl_d kp j (sub _ jk)).elim

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
