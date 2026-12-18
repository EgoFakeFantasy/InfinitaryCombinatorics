import PredictionSample

/-! Regularity yields one positive lower bound on cofinally many attached conditions. -/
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
section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate MeasureMap_d / measureMap_m (w P Q T I f) in M using I₀ :=
  ⟪Formula.satisfies_isPowerSet_iff(T,w) ∧
    Formula.satisfies_isFunctionFromTo_iff(f,P,I) ∧
    (∀ X ∈ I, CantorMass.meas_sat_l(w,T,X) ∧ ¬ CantorMass.null_sat_l(w,T,X)) ∧
    ∀ J, J ⊆ I → finite_sat_l(w,J) → ∀ X, Intersection_d(T,J,X) →
      ¬ CantorMass.null_sat_l(w,T,X) →
      ∃ z ∈ P, ∀ q ∈ P, ∀ Y ∈ J, entry_sat_l(q,Y,f) → entry_sat_l(z,q,Q)⟫

/-- A complete embedding of the order into a measure algebra is
unnecessary. Only finite intersections have to lift. -/
set_predicate Measured_d / measured_m (w P Q) in M using I₀ :=
  ⟪∃ T I f, MeasureMap_d(w,P,Q,T,I,f)⟫
end

theoremₛ uniform_mass (hw : M.IsOmega w) (target : Target_d pairs w κ)
    (pre : Preord_d M P Q) (data : MeasureMap_d pairs w P Q T I f)
    (flood : Flood_d M κ P h) :
    ∃ k S c R, M.mem k w ∧ Often_d M κ S ∧ M.MemberSubset R I ∧
      (∀ X, M.mem X R → ¬ CantorMass.Bound_d pairs w T k X) ∧
      (∀ q, M.mem q c → M.mem q P ∧ ∃ X, M.mem X R ∧ ent q X f) ∧
      ∀ i, M.mem i S → ∃ q, M.mem q c ∧ ∃ u, M.mem u P ∧ ent i u h ∧ ent q u Q := by
  obtain ⟨py,fn,meas,_⟩ := data
  obtain_dep ⟨B,co,hit⟩ := active_set Z flood
  obtainₛ U,un := ⟪κ ∪ w⟫
  obtainₛ J,_r,edge := ⟪i, k ∈ U | ∃ q ∈ P, entry_sat_l(i,q,h) ∧
    ∃ X ∈ I, entry_sat_l(q,X,f) ∧ ¬ CantorMass.bound_sat_l(w,T,k,X)⟫ using pairs
  obtain_dep ⟨k,S,hk,cs,link⟩ := pigeonhole Z target.1 target.2 (reflexive_size Z w)
    co (T := J) (by
      intro i hi
      obtain_dep ⟨q,hq,iq⟩ := hit i hi
      obtain_dep ⟨X,hx,qx⟩ := fn.2.2 q hq
      obtain ⟨good,no⟩ := meas X hx
      apply Classical.byContradiction
      intro none
      apply no
      apply (null_iff_bound Z hw py good.1).mpr
      intro k hk
      exact Classical.byContradiction fun bad => none ⟨k,hk,(edge i k).mpr
        ⟨(un i).mpr (.inl (co.1 i hi)),(un k).mpr (.inr hk),q,hq,iq,X,hx,qx,bad⟩⟩)
  obtainₛ R,cut := ⟪X ∈ I | ¬ CantorMass.bound_sat_l(w,T,k,X)⟫ using pairs
  obtainₛ c,cell := ⟪q ∈ P | ∃ X ∈ R, entry_sat_l(q,X,f)⟫
  refine ⟨k,S,c,R,hk,cs,fun X hx => ((cut X).mp hx).1,fun X hx => ((cut X).mp hx).2,
    fun q => (cell q).mp,fun i hi => ?_⟩
  obtain_dep ⟨q,hq,iq,X,hx,qx,big⟩ := ((edge i k).mp (link i hi).2).2.2
  exact ⟨q,(cell q).mpr ⟨hq,X,(cut X).mpr ⟨hx,big⟩,qx⟩,q,hq,iq,pre.1 q hq⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
