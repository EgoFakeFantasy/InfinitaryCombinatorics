import Formalizations.UniversalNull.ActualName

/-! Take the Boolean truth graph of that very name before any first marginal has been chosen. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth RandomInput
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A') (ro : Forest.Regular_d Ext A' T' K' H' z')
    (ba : BooleanZF.Cba_d tar K' H' z')

variable (ι : M.Domain → (Ext).Domain) (inj : Function.Injective ι)
    (all : ∀ a y, (Ext).mem y (ι a) ↔ ∃ x, M.mem x a ∧ ι x = y)
    (read : ∀ x, (Ext).mem x Γ ↔ ∃ p, Ω p ∧ ι p = x)
    (chk : ∀ a u, Check_d M b a u → Qval_d M B R B Ω u (ι a))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) (And.left ez)
local_alias "member" => image_member_l ι inj all

variable (hw : M.IsOmega w) (py : pow P w) (names : FactorNames_d M B R A T t)
    (book : ClosedBook_d M w P L) (vp : Qval_d M B R B Ω t P')
    (rand : Full_d pairs w P N O) (old : Forest.Regular_d M N O I J z)
    (ck : Check_d M b w k) (cl : Check_d M b L l)
    (cu : Check_d M b X u)
variable (tab : CoreTable_d pairs w P N I B R b k t l C G)
    (ff : fn h I D)
    (map : ∀ a Y, ent a Y h ↔ M.mem a I ∧ EventClosure_d M C S G a Y)
    (random : Full_d tar (ι w) P' A' T') (nat : (Ext).IsOmega (ι w))
variable (ground : BooleanZF.Cba_d pairs I J z) (data : CellPrice_d pairs w P N I J z g)
    (rows : RectRows_d pairs K D V F h g Q)
    (data' : CellPrice_d tar (ι w) P' A' K' H' z' g')
variable (top : ∀ p, M.mem p B → ent p b R)
    (ev : PoolEval_d M B b W r) (vr : Qval_d M B R B Ω r r')
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {D₀ K₀ F₀ Q₀ G₀ R₀ z₀ σ τ U₀ : M.Domain}
variable (src : BooleanZF.Cba_d pairs K H z)
open Samples.Average

section
variable (L₀ : M.Models ZF)
local_alias "I₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate ActualTable_d / actualTable_m (w B R b W t A T D F z V K Q X) in M using I₀,L₀,L₀.1 :=
  ⟪∃ u E Y, actualName_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,u) ∧
    Formula.satisfies_isCartesianProduct_iff(E,w,w) ∧
    Formula.satisfies_isCartesianProduct_iff(Y,D,E) ∧
    Birth.graph_sat_l(B,R,b,u,Y,X) ∧ Pricing.table_sat_l(w,D,K,X)⟫
end

include ord step big reg alg pr coord base emb hw py names book rand old ck cl tab ff map ground
  data rows top onto in
theoremₛ actual_table :
    ∃ X, ActualTable_d zf w B R b W t A T D F z V K Q X ∧
      Table_d M w D K X ∧ QuotedReadings Z B R w K D V z F Q X := by
  obtain_dep ⟨u,nu,view⟩ := actual_name Z ord step big reg alg pr coord base emb hw py names book
    rand old ck cl tab ff map ground data rows top enum onto
  obtainₛ E₀,pw := ⟪w × w⟫ using pairs
  obtainₛ Y,pe := ⟪D × E₀⟫ using pairs
  obtain_dep ⟨X,graph⟩ := truth_in_model Z B R b u Y ord step.base nu.1
  have table := make_table Z pw pe base graph
  refine ⟨X,⟨u,E₀,Y,nu,pw,pe,graph,table⟩,table,?_⟩
  intro Ω gs
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  have gb := gs.upward _ _ gp step.base (top _ (gs.proper _ gp).1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gs gb
  obtain_dep ⟨v,vu⟩ := name_value_l (R := R) (z := B) (U := Ω) nu.1
  obtain_dep ⟨Γ,trace,law⟩ := view Ω gs e chk inj full v vu
  have nz := preserves_zfc_l ord Z gs
  refine ⟨nz,e,Γ,v,inj,full,trace,law,graph_reads nz e inj full ?_⟩
  obtain_dep ⟨_,_,_,cells⟩ := graph
  intro x Y' xy
  obtain_dep ⟨_,C,one,hit⟩ := cells x Y' xy
  apply (hit.value_l zf ord gs gb vu e full chk).trans
  exact ⟨fun ⟨a,ha,h⟩ => (one a).mp ha ▸ h,fun h => ⟨x,(one x).mpr rfl,h⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
