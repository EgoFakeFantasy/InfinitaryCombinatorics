import GuardrailStart
import GuardrailInduction

/-! Construct limits and a dense family determined by singleton comparisons throughout the row. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
theoremₛ prepared (hw : M.IsOmega w) (sys : Row_system_d pairs δ F G b)
    (fs : Row_system_supp_d pairs false w F) (thin' : Thin_d pairs w δ X J)
    (steps : Steps_d pairs w b t P X K J δ F G) (root : Rooted_d pairs w δ X K P)
    (ha : M.mem α δ) : Prepared_d pairs w b t P X K F G α := by
  let ρ := ((((((((Definable.nilEnv w).push w).push b).push t).push P).push X).push K).push F).push G
  let φ : UnarySchema 8 := {
    code := closedₛ prepared_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i : φ.denote ρ i ↔ Prepared_d pairs w b t P X K F G i :=
    readₛ prepared_sat_l pairs Z.1 (ρ.push i) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply (rel α).mp
  apply (sys.conditions.1.mem ha).inductionWithin (φ.denote ρ)
  · obtain_dep ⟨C,sep⟩ := ZF.separation_exists_d zf φ.neg ρ α
    exact ⟨C,fun i => by simpa only [schema_eval,UnarySchema.neg,Formula.satisfies_neg_iff] using sep i⟩
  intro i oi le ih
  have id' : M.mem i δ := le.elim (fun eq => eq.symm ▸ ha)
    (fun h => sys.conditions.1.transitive α ha i h)
  have prev j (hj : M.mem j i) := (rel j).mp (ih j hj)
  apply (rel i).mpr
  intro B R hb hr
  have hi := sys.stages _ _ _ hb hr
  rcases oi.classify Z.1 with nil | ⟨j,_,succ⟩ | lim
  · refine ⟨?_,fun y _ => ⟨b,hi.base,fun j hj => (nil j hj).elim⟩⟩
    intro p hp
    have empty : ∀ u, ¬ M.mem u p := by
      intro u hu
      obtain_dep ⟨j,v,tag⟩ := (hi.rows _ hp).graph u hu
      exact nil j ((hi.rows _ hp).domain j v ⟨u,tag,hu⟩)
    have eq := Z.1.eq_of_same_members p b fun x =>
      ⟨fun h => (empty x h).elim,fun h => (sys.empty x h).elim⟩
    exact ⟨p,hp,hi.order.refl p hp,
      ⟨ZF.finite_empty_l pairs zf hw empty,fun x h => (empty x h).elim⟩,
      fun q hq _ => eq.symm ▸ hi.top q hq⟩
  · have ji := succ.predecessor_mem
    have jd := sys.conditions.1.transitive i id' j ji
    obtain_dep ⟨D,V,hd,hv⟩ := prefix_rows Z sys hb ji
    obtain_dep ⟨N,W,ca,named,next,good⟩ := steps i id' j succ D V B R hd hv hb hr
    have link := sys.links j i D V B R hd hv hb hr (oi.transitive.memberSubset ji)
    have ext : Extension pairs j i b t P D V B R W :=
      ⟨succ,sys.stages _ _ _ hd hv,hi,link,(maintain Z hw sys fs thin' steps jd D V hd hv).1,
        N,ca,named,next⟩
    obtain ⟨dense,start⟩ := prev j ji D V hd hv
    exact ⟨ext.display Z hw dense,ext.start Z good root jd start⟩
  exact ⟨display_limit Z hw sys fs lim hb hr (fun j hj D V hd hv => (prev j hj D V hd hv).1),
    start_limit Z hw sys lim id' hb hr root (fun j hj D V hd hv =>
      ⟨(maintain Z hw sys fs thin' steps (sys.conditions.1.transitive i id' j hj) D V hd hv).1,
        (prev j hj D V hd hv).2⟩)⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
