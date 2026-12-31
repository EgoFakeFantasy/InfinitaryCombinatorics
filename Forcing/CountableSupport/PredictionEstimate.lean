import PredictionMeasured
import PredictionSample

/-! A single response bounds all digits whose labels have a positive intersection. -/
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
theoremₛ estimate (hw : M.IsOmega w) (pre : Preord_d M P Q)
    (data : MeasureMap_d pairs w P Q T I f)
    (hl : M.mem l w) (al : M.mem a l) (pd : M.IsPowerSetOf D l)
    (ri : M.MemberSubset R I) (heavy : ∀ X, M.mem X R → ¬ CantorMass.Bound_d pairs w T a X)
    (cell : ∀ q, M.mem q c → M.mem q P ∧ ∃ X, M.mem X R ∧ ent q X f)
    (sub : M.MemberSubset S κ) (hd : M.mem d w)
    (respond : Responds_d M w κ P Q A L H h d k)
    (width : Widths_d pairs w r A) (hn : M.mem n w) (kn : M.mem k n) (nm : ent n m r)
    (dm : prod W d m) (dw : prod V D W)
    (ff : fin w F) (fw : M.MemberSubset F w) (fn : func g F c)
    (lab : ∀ x q, ent x q g → Label_d M S P Q h L H n x q) :
    card F V := by
  obtain ⟨py,map,meas,lower⟩ := data
  obtainₛ b,bf,edge := ⟪i ∈ F ↦ X ∈ R | ∃ q, entry_sat_l(i,q,g) ∧ entry_sat_l(q,X,f)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨q,hq,iq⟩ := fn.2.2 i hi
    obtain_dep ⟨X,_,qx⟩ := (cell q hq).2
    exact ⟨X,q,iq,qx⟩
  case unique =>
    rintro i _ X Y ⟨q,iq,qx⟩ ⟨p,ip,py⟩
    have e := fn.1.2 i p q ip iq
    subst p
    exact map.1.2 q X Y qx py
  case bound =>
    rintro i X _ ⟨q,iq,qx⟩
    obtain_dep ⟨Y,hy,qy⟩ := (cell q (fn.output_mem_of_pairMember iq)).2
    exact map.1.2 q Y X qy qx ▸ hy
  apply positive_count Z hw py hl al pd ff bf
    (fun X hx => ⟨(meas X (ri X hx)).1,heavy X hx⟩) dw
  intro J jr fj X meet big B bf' hit
  obtain_dep ⟨z,hz,low⟩ := lower J (fun Y hy => ri Y (jr Y hy)) fj X meet big
  obtain_dep ⟨y,my,read⟩ := reads_labels pre respond sub hn kn hz
  obtain_dep ⟨_,U,du,yu⟩ := (width n hn m nm d hd y).mp my
  refine CantorMass.trans Z (subset_size Z ?_ yu) (product Z du dm
    (reflexive_size Z d) (reflexive_size Z m))
  intro x hx
  have xf := bf' x hx
  obtain_dep ⟨Y,_,xy⟩ := bf.2.2 x xf
  obtain_dep ⟨_,q,xq,qy⟩ := (edge x Y).mp xy
  have qp := (cell q (fn.output_mem_of_pairMember xq)).1
  exact read x (fw x xf) q qp (lab x q xq) (low q qp Y (hit x hx Y xy) qy)

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
