import PredictionPartition

/-! Every sufficiently large measurable set hits the required fraction of words off the exception. -/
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
set_predicate Trace_d / imprint_m (U n X t) in M :=
  ⟪∃ x ∈ X, x ∉ U ∧ CantorMass.agree_sat_l(n,x,t)⟫

theoremₛ trace_mass (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (hl : M.mem l w) (kl : M.mem k l) (pd : M.IsPowerSetOf D l)
    (eu : Error_d pairs w P l U) (hn : M.mem n w) (pv : M.IsPowerSetOf V n)
    (sub : M.MemberSubset X P) (big : ¬ CantorMass.Bound_d pairs w P k X)
    (read : ∀ t, M.mem t A ↔ M.mem t V ∧ Trace_d M U n X t) :
    Lower_d pairs D A V := by
  obtainₛ C,cut := ⟪t ∈ P | Trace_d(U,n,X,t)⟫
  have dec : Decided_d M P C n := by
    intro s hs t ht same
    obtain_dep ⟨_,x,hx,no,agree⟩ := (cut s).mp hs
    exact (cut t).mpr ⟨ht,x,hx,no,CantorMass.link agree same⟩
  have cl : Clopen_d M w P C := ⟨fun t ht => ((cut t).mp ht).1,n,hn,dec⟩
  have words : Words_d M n C A := by
    intro t
    refine (read t).trans ?_
    rw [cut t,pv t]
    have nw := (hw.isOrdinal kp).transitive.memberSubset hn
    exact ⟨fun h => ⟨⟨(py t).mpr (fun i hi => nw i (h.1 i hi)),h.2⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2⟩⟩
  apply large_words Z hw py hn dec pv words
  intro cost
  have ec : Error_d pairs w P l C := ⟨open_of_clopen cl,light Z P ⟨D,pd,cost⟩⟩
  obtain_dep ⟨B,eb,un⟩ := error_add Z hw py hl kl eu ec
  apply big
  intro i _
  obtain_dep ⟨O,eo,_⟩ := empty_error Z hw P i
  refine ⟨O,B,eo,eb,fun x hx _ => (un x).mpr ?_⟩
  by_cases h : M.mem x U
  · exact .inl h
  exact .inr ((cut x).mpr ⟨sub x hx,x,hx,h,agree_self n x⟩)

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
