import PredictionDiagram

/-! Internal double counting with repeated labels and nonstandard finite spaces. -/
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
variable (M : Structure.{u}) in
set_predicate Incidence_d / incidences_m (I U H T) in M :=
  ⟪∀ v, v ∈ T ↔ ∃ i ∈ I, ∃ x ∈ U, kpair_sat_l(v,i,x) ∧ entry_sat_l(i,x,H)⟫

include Z in
theoremₛ incidences (I U H : M.Domain) : ∃ T, Incidence_d M I U H T := by
  obtainₛ W,rect := ⟪I × U⟫ using pairs
  obtainₛ T,cut := ⟪v ∈ W | ∃ i ∈ I, ∃ x ∈ U, kpair_sat_l(v,i,x) ∧ entry_sat_l(i,x,H)⟫
  refine ⟨T,fun v => (cut v).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain_dep ⟨i,hi,x,hx,tag,_⟩ := h
  exact (rect v).mpr ⟨i,hi,x,hx,tag⟩

/-- Counting by points. At most W labels occur at each point. -/
theoremₛ by_points (law : Incidence_d M I U H T) (rect : prod V U W)
    (cap : ∀ x, M.mem x U → ∀ B, (∀ i, M.mem i B ↔ M.mem i I ∧ ent i x H) →
      card B W) : card T V := by
  obtainₛ S,un := ⟪U ∪ T⟫
  obtainₛ J,_r,edge := ⟪x, v ∈ S | ∃ i, kpair_sat_l(v,i,x)⟫ using pairs
  obtain_dep ⟨G,_,sep,tag⟩ := tags Z rect
  apply pieces Z (I := U) (H := J) (K := G)
  · intro v hv
    obtain_dep ⟨i,_,x,hx,key,_⟩ := (law v).mp hv
    exact ⟨x,hx,(edge x v).mpr ⟨(un x).mpr (.inl hx),(un v).mpr (.inr hv),i,key⟩⟩
  · exact fun x y v _ _ _ => sep x y v
  intro x hx A D ha hd
  obtainₛ B,cut := ⟪i ∈ I | entry_sat_l(i,x,H)⟫
  obtainₛ f,fn,read := ⟪v ∈ A ↦ i ∈ B | kpair_sat_l(v,i,x)⟫ using pairs
  case total => exact fun v hv => ((edge x v).mp ((ha v).mp hv).2).2.2
  case unique => exact fun v _ _ _ a b => (pairs.injective a b).1
  case bound =>
    intro v i hv key
    obtain_dep ⟨j,hj,y,_,key',jy⟩ := (law v).mp ((ha v).mp hv).1
    obtain ⟨rfl,rfl⟩ := pairs.injective key key'
    exact (cut i).mpr ⟨hj,jy⟩
  refine CantorMass.trans Z ?_ (CantorMass.trans Z (cap x hx B cut) (tag x hx D hd).1)
  exact ⟨f,fn,fun v u i vi ui => kpair_unique_l M Z.1
    ((read v i).mp vi).2 ((read u i).mp ui).2⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
