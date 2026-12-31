import PredictionDefeat
import EDLaw
import EDStageLaw
import SmallGeneric
import SmallStage
import SmallCohen
import EscapeLaw
import PredictionLaw

/-! Orders with a small dense set preserve prediction for any alphabet. -/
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
theoremₛ dense_good (reg : M.IsRegularCardinal pairs κ) (lt : M.mem ν κ)
    (pre : Preord_d M P Q) (dense : Dense_set_d M P Q P C) (sz : card C ν) :
    Good_d M w κ A P Q := by
  intro L H ok h flood d hd k hk respond
  obtain_dep ⟨D,co,hit⟩ := active_set Z flood
  obtainₛ X,un := ⟪κ ∪ C⟫
  obtainₛ T,_r,edge := ⟪i, q ∈ X | ∃ u ∈ P,
    entry_sat_l(i,u,h) ∧ entry_sat_l(q,u,Q)⟫ using pairs
  obtain_dep ⟨q,S,hq,cs,link⟩ := pigeonhole Z reg lt sz co (T := T) (by
    intro i hi
    obtain_dep ⟨u,hu,iu⟩ := hit i hi
    obtain_dep ⟨q,⟨_,_,qu⟩,hq⟩ := dense.2 u hu (nz Z hu)
    exact ⟨q,hq,(edge i q).mpr ⟨(un i).mpr (.inl (co.1 i hi)),(un q).mpr (.inr hq),
      u,hu,iu,qu⟩⟩)
  apply defeat Z cs ok hd hk
  intro n hn kn
  have qp := (dense.1 q hq).1
  obtain_dep ⟨v,hv,vq,y,my,read⟩ := respond n hn kn q qp
  refine ⟨y,my,fun i hi => ?_⟩
  obtain_dep ⟨u,hu,iu,qu⟩ := ((edge i q).mp (link i hi).2).2.2
  exact read i (cs.1 i hi) u hu iu ⟨v,hv,pre.1 v hv,pre.2 v q u hv qp hu vq qu⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
/-- Finite satisfiability at a single coordinate. The opponent has to
cover the entire set of possible digits by one legal response. -/
set_predicate Compact_d / compact_m (w A) in M using I₀ :=
  ⟪∀ d ∈ w, ∀ n ∈ w, ∀ X, X ⊆ w →
    (∀ F, F ⊆ X → finite_sat_l(w,F) → ∃ y, Bounding.mark_sat_l(A,d,n,y) ∧ F ⊆ y) →
    ∃ y, Bounding.mark_sat_l(A,d,n,y) ∧ X ⊆ y⟫

theoremₛ finite_range (hw : M.IsOmega w) (fX : fin w X) (fn : func f X C) :
    ∃ B, M.MemberSubset B C ∧ fin w B ∧ ∀ x q, ent x q f → M.mem q B := by
  obtainₛ B,ran := ⟪ranₛ(f)⟫
  refine ⟨B,fun q hq => ((ran q).mp hq).elim fun _ xq => fn.output_mem_of_pairMember xq,
    ?_,fun x q xq => (ran q).mpr ⟨x,xq⟩⟩
  apply ZF.finite_image_l pairs zf hw fX (F := f)
  · exact ⟨fn.1,fn.2.1,fun x hx => (fn.2.2 x hx).imp fun q v => ⟨(ran q).mpr ⟨x,v.2⟩,v.2⟩⟩
  exact fun q hq => ((ran q).mp hq).elim fun x xq => ⟨x,fn.input_mem_of_pairMember xq,xq⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
