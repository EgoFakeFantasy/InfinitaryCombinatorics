import PredictionIncidence
import DiagramSuborder
import PreliminaryCover
import PredictionGood
import PredictionDiagram

/-! Multiply the pointwise slalom width by the reciprocal density bound. -/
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
/-- Counting by labels. Every label covers at least a 1/|D| fraction. -/
theoremₛ by_labels (law : Incidence_d M I U H T) (iu : prod V I U) (dt : prod L D T)
    (many : ∀ i, M.mem i I → ∀ A, (∀ x, M.mem x A ↔ M.mem x U ∧ ent i x H) →
      Lower_d pairs D A U) : card V L := by
  obtain_dep ⟨F,see,sep,tag⟩ := tags Z iu
  obtain_dep ⟨G,read,part⟩ := slices Z dt I F
  apply pieces Z (I := I) (H := F) (K := G)
  · intro v hv
    obtain_dep ⟨i,hi,x,_,key⟩ := (iu v).mp hv
    exact ⟨i,hi,see v i x hv key⟩
  · intro i j v hi hj hv iv jv
    obtain_dep ⟨d,_,t,_,code⟩ := (dt v).mp hv
    exact sep i j t ((read i hi v d t hv code).mp iv) ((read j hj v d t hv code).mp jv)
  intro i hi A B ha hb
  obtainₛ C,cut := ⟪x ∈ U | entry_sat_l(i,x,H)⟫
  obtainₛ R,rc := ⟪t ∈ T | entry_sat_l(i,t,F)⟫
  obtainₛ f,fn,edge := ⟪x ∈ C ↦ v ∈ R | kpair_sat_l(v,i,x)⟫ using pairs
  case total => exact fun x _ => pairs.total i x
  case unique => exact fun _ _ _ _ => kpair_unique_l M Z.1
  case bound =>
    intro x v hx code
    obtain ⟨xu,ix⟩ := (cut x).mp hx
    exact (rc v).mpr ⟨(law v).mpr ⟨i,hi,x,xu,code,ix⟩,
      see v i x ((iu v).mpr ⟨i,hi,x,xu,code⟩) code⟩
  have cr : card C R :=
    ⟨f,fn,fun x y v a b => (pairs.injective ((edge x v).mp a).2 ((edge y v).mp b).2).2⟩
  obtain_dep ⟨W,dc,le⟩ := many i hi C cut
  exact CantorMass.trans Z (tag i hi A ha).2
    (CantorMass.trans Z le (product Z dc (part i hi B R hb rc) (reflexive_size Z D) cr))

theoremₛ multiplicity (hw : M.IsOmega w) (fi : fin w I) (fu : fin w U) (hu : M.mem u U)
    (dw : prod L D W)
    (many : ∀ i, M.mem i I → ∀ A, (∀ x, M.mem x A ↔ M.mem x U ∧ ent i x H) →
      Lower_d pairs D A U)
    (cap : ∀ x, M.mem x U → ∀ B, (∀ i, M.mem i B ↔ M.mem i I ∧ ent i x H) →
      card B W) : card I L := by
  obtain_dep ⟨T,law⟩ := incidences Z I U H
  obtainₛ V,iu := ⟪I × U⟫ using pairs
  obtainₛ X,dt := ⟪D × T⟫ using pairs
  obtainₛ Y,uw := ⟪U × W⟫ using pairs
  obtainₛ R,wu := ⟪W × U⟫ using pairs
  obtainₛ S,dr := ⟪D × R⟫ using pairs
  obtainₛ B,lu := ⟪L × U⟫ using pairs
  have tr := CantorMass.trans Z (by_points Z law uw cap) (swap Z uw wu)
  exact divide_right Z hw fi fu hu iu lu (CantorMass.trans Z (by_labels Z law iu dt many)
    (CantorMass.trans Z (product Z dt dr (reflexive_size Z D) tr) (unassoc Z dw lu wu dr)))

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
