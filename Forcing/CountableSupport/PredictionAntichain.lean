import PredictionTests

/-! One countable set of deciding conditions suffices for every digit. At a limit of uncountable cofinality one earlier column contains it. -/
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
set_predicate Options_d / options_m (w κ b t P L D V A f d n X) in M :=
  ⟪antichain_sat_l(D,V,D,X) ∧ ∀ p ∈ D, Move_d(w,κ,b,t,P,L,D,V,A,f,d,n,p) →
    ∃ q ∈ X, cmp_sat_l(D,V,D,p,q) ∧ Move_d(w,κ,b,t,P,L,D,V,A,f,d,n,q)⟫

theoremₛ options (hw : M.IsOmega w) (O : order D V D) (cc : Ccc_d M pairs w D V D)
    (control : Controls_d M w κ b t P L D V A f d k) :
    ∃ S, M.MemberSubset S D ∧ card S w ∧ ∀ n, M.mem n w → M.mem k n →
      ∀ p, M.mem p D → ∃ q, M.mem q S ∧ cmp D V D p q ∧ Move_d M w κ b t P L D V A f d n q := by
  let ρ := (((((((((((Definable.nilEnv w).push w).push κ).push b).push t).push P).push L).push D).push V).push A).push f).push d
  let φ : BinarySchema 11 := {
    code := closedₛ options_m (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n X : φ.denote ρ n X ↔ Options_d M w κ b t P L D V A f d n X :=
    readₛ options_sat_l M Z.1 ((ρ.push n).push X)
      (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,g,fn,choose⟩ := ZFC.collect_choice_l pairs Z φ ρ w (by
    intro n _
    obtainₛ U,cut := ⟪p ∈ D | Move_d(w,κ,b,t,P,L,D,V,A,f,d,n,p)⟫
    obtain_dep ⟨X,sub,ant,maximal⟩ := antichain_subset_l Z O U
    refine ⟨X,(rel n X).mpr ⟨ant,fun p hp h => ?_⟩⟩
    obtain_dep ⟨q,hq,cmp⟩ := maximal p ((cut p).mpr ⟨hp,h⟩) hp (nz Z hp)
    exact ⟨q,hq,cmp,((cut q).mp (sub q hq)).2⟩)
  have data n X (nx : ent n X g) := (rel n X).mp (choose n X nx)
  obtainₛ H,ran := ⟪ranₛ(g)⟫
  obtainₛ S,un := ⟪⋃H⟫
  refine ⟨S,?_,?_,?_⟩
  · intro p hp
    obtain_dep ⟨X,hx,px⟩ := (un p).mp hp
    obtain_dep ⟨n,nx⟩ := (ran X).mp hx
    exact ((data n X nx).1.1 p px).1
  · have inf : M.IsInfiniteCardinal pairs w w := ⟨ZF.omega_cardinal_l pairs zf hw,reflexive_size Z w⟩
    apply ZFC.infinite_union_l pairs Z hw inf
      (small_range Z inf.1.1 (reflexive_size Z w) fn.1 fn.2.1 ran) un
    intro X hx
    obtain_dep ⟨n,nx⟩ := (ran X).mp hx
    exact cc X (data n X nx).1
  intro n hn kn p hp
  obtain_dep ⟨X,_,nx⟩ := fn.2.2 n hn
  obtain_dep ⟨r,hr,rp,m⟩ := control n hn kn p hp
  obtain_dep ⟨q,hq,⟨s,sr,sq⟩,hit⟩ := (data n X nx).2 r hr m
  exact ⟨q,(un q).mpr ⟨X,(ran X).mpr ⟨n,nx⟩,hq⟩,
    ⟨s,⟨sr.1,sr.2.1,O.trans _ _ _ sr.1 hr hp sr.2.2 rp⟩,sq⟩,hit⟩

def Long (w γ : M.Domain) : Prop := ∀ X, card X w → ¬ Often_d M γ X

variable (M : Structure.{u}) in
set_predicate Stage_d / stage_m (F p i) in M := ⟪∃ B, entry_sat_l(i,B,F) ∧ p ∈ B⟫

variable (hw : M.IsOmega w) (sys : Row_system_d pairs δ F G b)
    (fs : Row_system_supp_d pairs false w F) (lim : M.IsLimitOrdinal γ)
    (hd : ent γ D F) (hv : ent γ V G)
include hw sys fs lim hd hv

/-- Only the supports must be finite. The set of conditions can have
any size below the cofinality of the limit. -/
theoremₛ capture_small (o : ord ν) (long : Long Z ν γ)
    (sub : M.MemberSubset S D) (size : card S ν) :
    ∃ i B R, M.mem i γ ∧ ent i B F ∧ ent i R G ∧ M.MemberSubset S B := by
  let ρ := (Definable.nilEnv w).push F
  let φ : BinarySchema 1 := {
    code := closedₛ stage_m (.bound 2) (.bound 1) .newest }
  have rel p i : φ.denote ρ p i ↔ Stage_d M F p i :=
    readₛ stage_sat_l M Z.1 ((ρ.push p).push i)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := S) (Y := γ) (by
    intro p hp
    obtain_dep ⟨i,B,_,hi,hb,_,pb⟩ := earlier Z hw sys fs lim hd hv (sub p hp)
    exact ⟨i,hi,(rel p i).mpr ⟨B,hb,pb⟩⟩)
  obtainₛ X,ran := ⟪ranₛ(g)⟫
  have xg : M.MemberSubset X γ := by
    intro i hi
    obtain_dep ⟨_,pi⟩ := (ran i).mp hi
    exact fn.output_mem_of_pairMember pi
  obtain_dep ⟨i,hi,low⟩ := bounded Z lim xg
    (long X (small_range Z o size fn.1 fn.2.1 ran))
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z sys hd hi
  refine ⟨i,B,R,hi,hb,hr,fun p hp => ?_⟩
  obtain_dep ⟨j,_,pj⟩ := fn.2.2 p hp
  obtain_dep ⟨C,hc,pc⟩ := (rel p j).mp (law p j pj)
  have ji := low j ((ran j).mpr ⟨p,pj⟩)
  obtain_dep ⟨_,J,_,hj⟩ := prefix_rows Z sys hb ji
  exact (sys.links _ _ _ _ _ _ hc hj hb hr ((lim.1.mem hi).transitive.memberSubset ji)).mem p pc

theoremₛ capture (long : Long Z w γ) (sub : M.MemberSubset S D) (size : card S w) :
    ∃ i B R, M.mem i γ ∧ ent i B F ∧ ent i R G ∧ M.MemberSubset S B :=
  capture_small Z hw sys fs lim hd hv (hw.isOrdinal kp) long sub size

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
