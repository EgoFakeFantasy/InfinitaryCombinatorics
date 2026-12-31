import PredictionVictory
import EscapeBlock
import PredictionInitial
import PredictionIteration

/-! Apply the prediction theorem to the actual guardrail row, using only the responses forced by iterands after the selected block. -/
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
variable (I₀ : kpair_convention_l.Interpretation M) in
/-- A single guardrail row supplies the display property and the slot
embeddings for every prediction system under consideration. -/
set_predicate Mixed_d / mixed_m (w b t P u δ S F G) in M using I₀ :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ check_sat_l(b,P,u) ∧
    row_system_sat_l(δ,F,G,b) ∧ row_system_supp_sat_l[false] (w,F) ∧
    Loaded_d(δ,b,S,F,G) ∧ AllCCC_d(w,F,G) ∧
    ∃ Y A H W E T Q B, Fixed_d(w,b,δ,P,Y,A,H,W,E,T,Q,B) ∧
      Along_d(w,b,t,P,E,H,T,Q,δ,F,G)⟫

variable (M : Structure.{u}) in
set_predicate First_d / first_m (w κ b t P u S L K) in M :=
  ⟪preord_sat_l(P,K) ∧ Matrix.Free_d(w,P,K,L) ∧
    (∃ o, top_sat_l(P,K,o) ∧ check_sat_l(b,o,t)) ∧
    ∃ v, check_sat_l(b,K,v) ∧ ∀ i ∈ κ, Pick_d(S,i,u,v,t)⟫

variable (mix : Mixed_d pairs w b t P u δ S F G)
include mix

theoremₛ factor (hj : M.mem j δ) (s : M.SuccessorOf j i)
    (hd : ent i D F) (hv : ent i V G) (hb : ent j B F) (hr : ent j R G)
    (pick : Pick_d M S i u W t) : Extension pairs i j b t P D V B R W := by
  obtain_dep ⟨hw,cp,sys,fs,loaded,_,_,_,_,_,_,_,_,_,fixed₀,along⟩ := mix
  obtain ⟨named,next⟩ := loaded _ _ hj s _ _ _ _ _ _ _ hd hv hb hr pick
  have ij := (sys.conditions.1.mem hj).transitive.memberSubset s.predecessor_mem
  obtain_dep ⟨h,hh⟩ := inhabited Z fixed₀.1
  obtain_dep ⟨_,_,_,cat,book,_,steps⟩ := along h hh
  obtain_dep ⟨_,_,_,tables⟩ := fixed₀.2.2.2.1
  have thin' := trials_thin Z hw fixed₀.2.2.1 tables cat book
  have seat := (maintain Z hw sys fs thin' steps (sys.conditions.1.transitive _ hj _ s.predecessor_mem)
    D V hd hv).1
  exact ⟨s,sys.stages _ _ _ hd hv,sys.stages _ _ _ hb hr,
    sys.links _ _ _ _ _ _ hd hv hb hr ij,seat,u,cp,named,next⟩

theoremₛ initial_block (target : Target_d pairs w κ) (first : First_d M w κ b t P u S L K)
    (legal : Alphabet_d M w A) : Holds_d M w κ b t P L F G A κ := by
  intro _ D V hd hv
  obtain_dep ⟨hw,cp,sys,fs,loaded,cc,_,_,_,_,E,_,_,_,fixed₀,along⟩ := mix
  obtain_dep ⟨pre,book,⟨o,top',co⟩,v,ck,pick⟩ := first
  obtain_dep ⟨_,_,_,paint⟩ := fixed₀.2.2.2.1
  obtain_dep ⟨U,vis⟩ := visible Z b t E D V
  have dense := row_dense Z hw sys fs fixed₀.2.2.1 paint fixed₀.1 along hd hv vis
  exact initial Z hw target sys fs hd hv (cc _ _ _ hd hv) fixed₀.2.2.1 vis dense
    (fun _ hi => axes Z hw fixed₀ sys fs along loaded hd hv (fun _ h => h) cp ck pick hi)
    co top' pre book legal

theoremₛ through (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (target : Target_d pairs w κ) (first : First_d M w κ b t P u S L K)
    (legal : Alphabet_d M w A)
    (pass : ∀ i j, M.mem j δ → M.SuccessorOf j i → M.MemberSubset κ i →
      ∀ B R, ent i B F → ent i R G → ∃ W, Pick_d M S i u W t ∧ Sound Z w κ b A P B R W)
    (hd : ent α D F) (hv : ent α V G) (sub : M.MemberSubset κ α) :
    Resists_d M w κ b t P L D V A := by
  have sys := mix.2.2.1
  have ha := (sys.conditions.2.2 α).mpr ⟨D,hd⟩
  apply iteration Z enum onto mix.1 target legal sys mix.2.2.2.1 mix.2.2.2.2.2.1
    (initial_block Z mix target first legal) _ ha sub D V hd hv
  intro i j hj s ki B R C J hb hr hc hh
  obtain_dep ⟨W,pick,ok⟩ := pass i j hj s ki B R hb hr
  exact ⟨W,factor Z mix hj s hb hr hc hh pick,ok⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
