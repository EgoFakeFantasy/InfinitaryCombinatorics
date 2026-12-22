import Formalizations.UniversalNull.SampleExtension
import PredictionCount
import GuardrailDirected

/-! The multiplicity bound for slalom names needs only a panel of
directed sets. The trials and every set counted below are internal. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth Guardrail.Prediction
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs

variable (M : Structure.{u}) in
set_predicate DirectedPanel_d / directedPanel_m (D V J F) in M :=
  ⟪∀ j ∈ J, ∃ U, entry_sat_l(j,U,F) ∧ Birth.base_sat_l(D,V,D,U) ∧
    ∀ W, entry_sat_l(j,W,F) → Formula.satisfies_extensionalEq_iff_eq(W,U)⟫

theoremₛ sample_bound (hw : M.IsOmega w) (ord : Cond_order_d M D V D)
    (panel : DirectedPanel_d M D V J F) (tr : Trials_d pairs w J I L)
    (size : fin B) (ff : fn f B D)
    (freq : ∀ i p, ent i p f → Frequent_d pairs L F n p)
    (dw : prod C n W)
    (cap : ∀ q, M.mem q D → ∀ X, M.MemberSubset X B →
      (∀ i, M.mem i X → ∀ p, ent i p f → ent q p V) → card X W) :
    card B C := by
  obtainₛ A,ran := ⟪ranₛ(f)⟫
  obtain_dep ⟨k,hk,le⟩ := size
  have small : fin A := ⟨k,hk,small_range Z ((hw.isOrdinal kp).mem hk) le ff.1 ff.2.1 ran⟩
  obtain_dep ⟨U,hu,all⟩ := jointly Z hw tr small (F := F) (n := n) (by
    intro p hp
    obtain_dep ⟨i,ip⟩ := (ran p).mp hp
    exact freq i p ip)
  obtain_dep ⟨sub,fu,t,ht⟩ := tr.1 U hu
  obtainₛ S,un := ⟪B ∪ U⟫
  obtainₛ H,_graph,edge := ⟪i,j ∈ S | ∃ p, entry_sat_l(i,p,f) ∧ vote_sat_l(F,p,j)⟫ using pairs
  apply multiplicity Z hw ⟨k,hk,le⟩ fu ht dw (H := H)
  · intro i hi Y cut
    obtain_dep ⟨p,_,ip⟩ := ff.2.2 i hi
    apply all p ((ran p).mpr ⟨i,ip⟩) Y
    intro j
    refine (cut j).trans ⟨?_,?_⟩
    · rintro ⟨hj,ij⟩
      obtain_dep ⟨q,iq,vote⟩ := ((edge i j).mp ij).2.2
      exact ⟨hj,ff.1.2 i q p iq ip ▸ vote⟩
    rintro ⟨hj,vote⟩
    exact ⟨hj,(edge i j).mpr ⟨(un i).mpr (.inl hi),(un j).mpr (.inr hj),p,ip,vote⟩⟩
  intro j hj X cut
  obtain_dep ⟨G,jg,⟨gd,_,⟨b,hb⟩,meet⟩,unique⟩ := panel j (sub j hj)
  obtainₛ Y,part := ⟪p ∈ A | p ∈ G⟫
  have fy := ZF.finite_subset_l pairs zf small (fun p h => ((part p).mp h).1)
  obtain_dep ⟨q,hq,lower⟩ := Guardrail.finite_lower Z hw ord gd hb meet
    (fun p h => ((part p).mp h).2) fy
  refine cap q (gd q hq) X (fun i h => ((cut i).mp h).1) ?_
  intro i hi p ip
  obtain_dep ⟨r,ir,K,jk,rk⟩ := ((edge i j).mp ((cut i).mp hi).2).2.2
  have rg : M.mem r G := unique K jk ▸ rk
  exact lower p ((part p).mpr ⟨(ran p).mpr ⟨i,ip⟩,ff.1.2 i r p ir ip ▸ rg⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
