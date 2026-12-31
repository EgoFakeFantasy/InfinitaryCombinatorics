import Formalizations.UniversalNull.ResidualBound
import Formalizations.UniversalNull.OccurrenceName
import Formalizations.UniversalNull.ExhaustiveMarginal
import Formalizations.UniversalNull.SmallDigit
import Formalizations.UniversalNull.FiniteAntichain

/-! Exhaustion of a dense family closed under finite disjoint joins.
Take the internal maximal antichain in it. The union of its conditions
has a countable subfamily with the same essential supremum. A finite
approximation from this family leaves arbitrarily small price. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal

variable (hw : M.IsOmega w) (random : Full_d pairs w P D V)
    (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)

include hw random reg alg in
theoremₛ exhaustive_of_controlled (pr : Probability_d pairs w B S z g)
    (control : Controlled Z hw P D B g) : Exhaustive_d pairs w B S z g := by
  intro W wb nz E eb ew dense closed m hm
  have py := random.2.1.1
  let n : Mesh Z hw := ⟨m,hm⟩
  have ds : Dense_d M B S z (fun X => M.mem X E) W := by
    intro q hq
    obtain ⟨a,ae,az,aq⟩ := dense q hq.1 hq.2.1 hq.2.2
    exact ⟨a,⟨eb _ ae,az,aq⟩,ae⟩
  obtain ⟨I,ant,sp,pred⟩ := antichain_dense_l Z (Forest.boolean_order Z alg) wb ds
  obtain ⟨a,ai,_⟩ := pred _ ⟨wb,nz,alg.order.refl _ wb⟩
  obtainₛ J,un := ⟪⋃I⟫
  have jd x (xj : M.mem x J) : M.mem x D := by
    obtain ⟨b,bi,xb⟩ := (un x).mp xj
    exact (((reg.1 _).mp (ant.1 _ bi).1).1 _ xb).1
  have meas x h := ((random.1 x).mp (jd x h)).1
  obtain ⟨A,sup⟩ := supremum Z hw py meas
  obtain ⟨b,op,rep⟩ := event_of_meas Z hw random sup.1
  have hb := (reg.1 b).mpr op
  have le : ent W b S := by
    apply cover_le Z alg wb hb _ pred (fun t h => (ant.1 _ h).1)
    intro t ti
    refine (reg.2.2 _ _).mpr ⟨(ant.1 _ ti).1,hb,?_⟩
    intro x xt
    have xj := (un x).mpr ⟨t,ti,xt⟩
    exact (rep x).mpr ⟨jd _ xj,sup.2.1 x xj⟩
  obtain ⟨K,count,kj,union⟩ := sup.2.2
  obtain ⟨U,_,L,err,_,_,fl,lk,hit⟩ := finite_approx Z hw py count
    (fun t h => meas t (kj _ h)) union (n+1+1+1+1).mem
  obtain ⟨X,xe,lx⟩ := pack_finite Z hw reg alg eb closed ant
    (fun t h => (sp t h).1) ⟨a,ai⟩ fl (fun x h => (un x).mp (kj _ (lk x h)))
  obtain ⟨Y,yb,dis,join⟩ := remainder Z hw alg wb (eb _ xe) (ew _ xe)
  refine ⟨X,xe,Y,yb,dis,join,?_⟩
  intro r k yr mk
  by_cases zy : Y = z
  · exact (pr.2.1 _ _ yr).2.1 zy _ _ mk
  obtain ⟨R,supr,ry⟩ := open_represents Z hw random ((reg.1 _).mp yb)
  have rd := positive_representative Z hw random reg zy supr.1 ry
  have rY := (ry _).mpr ⟨rd,almost_incl Z hw P (fun _ h => h)⟩
  have yw := ((join.2 _ wb).mp (alg.order.refl _ wb)).2
  have ra := ((rep _).mp (((reg.2.2 _ _).mp le).2.2 _ (((reg.2.2 _ _).mp yw).2.2 _ rY))).2
  have cheap := residual_bound Z hw random reg alg (eb _ xe) yb dis rY ra fl lx err hit
  exact control _ _ yb supr.1 ry n cheap r k yr mk

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
