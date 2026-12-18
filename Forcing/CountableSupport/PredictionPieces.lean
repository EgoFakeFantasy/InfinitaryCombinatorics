import PredictionDense

/-! On a centered piece, a finite choice of attached labels has a common extension. -/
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
set_predicate Label_d / label_m (S P Q h L H n x q) in M :=
  ⟪∃ i ∈ S, Matrix.ReadDigit_d(L,H,i,n,x) ∧
    ∃ u ∈ P, entry_sat_l(i,u,h) ∧ entry_sat_l(q,u,Q)⟫

theoremₛ labels (link : ∀ i, M.mem i S →
      ∃ q, M.mem q c ∧ ∃ u, M.mem u P ∧ ent i u h ∧ ent q u Q)
    (read : ∀ x, M.mem x F → ∃ i, M.mem i S ∧ Matrix.ReadDigit_d M L H i n x) :
    ∃ f, func f F c ∧ ∀ x q, ent x q f → Label_d M S P Q h L H n x q := by
  let ρ := (((((((Definable.nilEnv S).push S).push P).push Q).push h).push L).push H).push n
  let φ : BinarySchema 7 := {
    code := closedₛ label_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x q : φ.denote ρ x q ↔ Label_d M S P Q h L H n x q :=
    readₛ label_sat_l M Z.1 ((ρ.push x).push q)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := F) (Y := c) (by
    intro x hx
    obtain_dep ⟨i,hi,val⟩ := read x hx
    obtain_dep ⟨q,hq,u⟩ := link i hi
    exact ⟨q,hq,(rel x q).mpr ⟨i,hi,val,u⟩⟩)
  exact ⟨f,fn,fun x q xq => (rel x q).mp (law x q xq)⟩

theoremₛ reads_labels (pre : Preord_d M P Q)
    (respond : Responds_d M w κ P Q A L H h d k)
    (sub : M.MemberSubset S κ) (hn : M.mem n w) (kn : M.mem k n)
    (hz : M.mem z P) :
    ∃ y, mark A d n y ∧ ∀ x, M.mem x w → ∀ q, M.mem q P →
      Label_d M S P Q h L H n x q → ent z q Q → M.mem x y := by
  obtain_dep ⟨v,hv,vz,y,my,read⟩ := respond n hn kn z hz
  refine ⟨y,my,fun x hx q hq hit zq => ?_⟩
  obtain_dep ⟨i,hi,val,u,hu,iu,qu⟩ := hit
  exact read i (sub i hi) u hu iu ⟨v,hv,pre.1 v hv,pre.2 v q u hv hq hu
    (pre.2 v z q hv hz hq vz zq) qu⟩ x hx val

theoremₛ centered_good (hw : M.IsOmega w) (target : Target_d pairs w κ)
    (pre : Preord_d M P Q) (center : Centered.Sigma_d pairs w P Q)
    (compact : Compact_d pairs w A) : Good_d M w κ A P Q := by
  intro L H ok h flood d hd k hk respond
  obtain_dep ⟨C,sz,cover,piece⟩ := center
  obtain_dep ⟨c,S,hc,co,link⟩ := one_piece Z target.1 target.2 sz cover flood
  apply defeat Z co ok hd hk
  intro n hn kn
  obtainₛ X,cut := ⟪x ∈ w | ∃ i ∈ S, Matrix.ReadDigit_d(L,H,i,n,x)⟫
  obtain_dep ⟨y,my,all⟩ := compact d hd n hn X (fun x hx => ((cut x).mp hx).1) (by
    intro F sub ff
    obtain_dep ⟨f,fn,lab⟩ := labels Z (L := L) (H := H) (n := n) (F := F) link
      (fun x hx => ((cut x).mp (sub x hx)).2)
    obtain_dep ⟨B,bc,fb,ran⟩ := finite_range Z hw ff fn
    obtain_dep ⟨z,hz,low⟩ := (piece c hc).2 B bc fb
    obtain_dep ⟨y,my,read⟩ := reads_labels pre respond co.1 hn kn hz
    refine ⟨y,my,fun x hx => ?_⟩
    obtain_dep ⟨q,hq,xq⟩ := fn.2.2 x hx
    exact read x ((cut x).mp (sub x hx)).1 q ((piece c hc).1 q hq)
      (lab x q xq) (low q (ran x q xq)))
  exact ⟨y,my,fun i hi x hx val => all x ((cut x).mpr ⟨hx,i,hi,val⟩)⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
