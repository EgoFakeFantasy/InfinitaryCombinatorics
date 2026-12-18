import PredictionPrefix

/-! An internal sequence of null sets eventually contains each real. The cutoff depends on the real. -/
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
open DiagramCodes InternalRelation
open CantorMass

theoremₛ null_tail (hw : M.IsOmega w) (target : Target_d pairs w κ)
    (power : M.IsPowerSetOf P w) (code : Prefixes pairs w A)
    (victory : Victory_d pairs w κ A) :
    Tail pairs (CantorMass.membership pairs w P).dual κ := by
  obtain_dep ⟨B,E,h,a,blocks,names,fh,step,pos,alpha,ok⟩ := code
  obtain_dep ⟨f,rows,sweep⟩ := victory
  obtain_dep ⟨C,fn⟩ := rows.1
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ r,fr,read := ⟪i ∈ κ ↦ X ∈ Q | ∃ v, entry_sat_l(i,v,f) ∧
    Centered.predicted_sat_l(w,P,E,v,X)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨v,_,iv⟩ := fn.2.2 i hi
    obtainₛ X,cut := ⟪x ∈ P | Centered.prefixHit_sat_l(w,E,v,x)⟫
    exact ⟨X,v,iv,cut⟩
  case unique =>
    rintro i _ X Y ⟨v,iv,l⟩ ⟨u,iu,r⟩
    have eq := fn.1.2 i v u iv iu
    subst u
    exact Z.1.eq_of_same_members X Y (fun x => (l x).trans (r x).symm)
  case bound => exact fun _ X _ ⟨_,_,p⟩ => (pq X).mpr fun x e => ((p x).mp e).1
  refine ⟨r,⟨Q,fr⟩,?_,fun x hx => ?_⟩
  · intro i X ix
    obtain_dep ⟨_,v,iv,p⟩ := (read i X).mp ix
    exact Centered.null_test Z hw power names (rows.2 i v iv) p
  obtain_dep ⟨g,fg,ga,enc⟩ := prefix_codes Z hw blocks names fh alpha x
  obtain_dep ⟨b,hb,tail⟩ := tail_matches Z hw target sweep fg (by
    intro n z nz
    have hn := fg.input_mem_of_pairMember nz
    obtain_dep ⟨m,_,nm⟩ := pos.1.2.2 n hn
    exact ⟨m,ok n hn m nm,ga n z m nz nm⟩)
  refine ⟨b,hb,fun i hi bi X ix no => ?_⟩
  obtain_dep ⟨_,v,iv,p⟩ := (read i X).mp ix
  apply no
  apply (p x).mpr
  refine ⟨hx,fun n hn => ?_⟩
  obtain_dep ⟨j,hj,nj,y,_,jy,yg⟩ := tail i hi bi v iv n hn
  obtain_dep ⟨m,hm,jm⟩ := fh.2.2 j hj
  obtain_dep ⟨t,_,tm,_,_,patch⟩ := decompose Z m x
  obtain_dep ⟨z,_,tz⟩ := names.1.2.2 t (block_of_sub Z hw blocks hm tm)
  have eq := fg.1.2 j y z yg (enc j m jm t tm (patch_on patch) z tz)
  subst z
  exact ⟨j,hj,nj,m,t,y,step j m jm,tz,jy,patch_on patch⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
