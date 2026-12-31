import DiagramLocalization
import PredictionTransfer
import PredictionRows

/-! Escape from the family of amplified widths implies escape from each original slalom. -/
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
theoremₛ first_factor (rect : prod W d m) (ht : M.mem t d) : card m W := by
  obtainₛ f,fn,law := ⟪i ∈ m ↦ p ∈ W | kpair_sat_l(p,t,i)⟫ using pairs
  case total => exact fun i _ => pairs.total t i
  case unique => exact fun _ _ _ _ => kpair_unique_l M Z.1
  case bound => exact fun i p hi key => (rect p).mpr ⟨t,ht,i,hi,key⟩
  exact ⟨f,fn,fun i j p ip jp => (pairs.injective ((law i p).mp ip).2 ((law j p).mp jp).2).2⟩

theoremₛ local_tail (hw : M.IsOmega w) (target : Target_d pairs w κ)
    (law : Widths_d pairs w h A) (victory : Victory_d pairs w κ A) :
    Tail pairs (localSystem pairs w h) κ := by
  obtain_dep ⟨f,rows,sweep⟩ := victory
  refine ⟨f,rows.1,rows.2,fun s hs => ?_⟩
  change DiagramCodes.slots pairs w h s at hs
  obtainₛ U,pow := ⟪𝒫(w)⟫
  obtainₛ g,fn,read := ⟪n ∈ w ↦ y ∈ U | ∀ x, x ∈ y ↔ x ∈ w ∧ entry_sat_l(n,x,s)⟫ using pairs
  case total =>
    intro n _
    obtainₛ y,cut := ⟪x ∈ w | entry_sat_l(n,x,s)⟫
    exact ⟨y,cut⟩
  case unique =>
    exact fun _ _ x y a b => Z.1.eq_of_same_members x y fun t => (a t).trans (b t).symm
  case bound => exact fun _ y _ e => (pow y).mpr fun x hx => ((e x).mp hx).1
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨d,step,hd⟩ := hw.1.2 o ho
  obtain_dep ⟨a,ha,pass⟩ := tail Z target sweep (g := g) hd (by
    intro k _ n hn _
    obtain_dep ⟨y,hy,ny⟩ := fn.2.2 n hn
    obtain_dep ⟨m,_,nm,B,bm,hit⟩ := hs.2 n hn
    obtainₛ W,rect := ⟪d × m⟫ using pairs
    refine ⟨y,(law n hn m nm d hd y).mpr ⟨(pow y).mp hy,W,rect,?_⟩,ny⟩
    refine CantorMass.trans Z ?_ (first_factor Z rect step.predecessor_mem)
    refine subset_size Z ?_ bm
    intro x hx
    obtain ⟨xw,nx⟩ := ((((read n y).mp ny).2 x).mp hx)
    exact hit x xw nx)
  refine ⟨a,ha,fun i hi ai v iv caught => ?_⟩
  obtain_dep ⟨t,ht,late⟩ := caught
  obtain_dep ⟨n,hn,tn,x,hx,nx,y,ny,out⟩ := pass i hi ai v iv t ht
  have nt : ¬ M.mem n t := fun e =>
    KP.mem_irrefl_d kp n (((hw.isOrdinal kp).mem hn).transitive t tn n e)
  exact out ((((read n y).mp ny).2 x).mpr ⟨hx,late n hn nt x hx nx⟩)

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
