import Formalizations.UniversalNull.SampleMixture

/-! A joint trial filter retains the original denominators on both
marginals. This prevents the lower bound for an early format from
deteriorating when more formats are included. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

open CantorMass
local_alias "prod" => M.IsCartesianProduct pairs
variable {N O M' N' Q' J' I' U' V' L' F' G' E' B' D' : M.Domain}

variable (left : Trials_d pairs w J I L) (right : Trials_d pairs w K H E)
    (blocks : Blocks_d pairs I H P)
    (read : ∀ W, M.mem W O ↔ M.MemberSubset W P ∧ Wide_d pairs L E W)
include left right blocks read

theoremₛ first_frequency (fr : Frequent_d pairs L F n x)
    (hit : ∀ a, M.mem a J → Vote_d M F x a → ∀ b, M.mem b K →
      ∀ c, KPair_d M c a b → Vote_d M T y c) : Frequent_d pairs O T n y := by
  obtain_dep ⟨X,xl,ok⟩ := fr
  obtainₛ W,cut := ⟪D ∈ P | enough_sat_l(T,n,y,D)⟫ using pairs
  refine ⟨W,(read W).mpr ⟨fun _ h => ((cut _).mp h).1,X,xl,H,right.2.1.2.1,?_⟩,
    fun _ h => ((cut _).mp h).2⟩
  intro U ux V vh D uv
  have ui := left.2.1.1 X xl U ux
  refine (cut D).mpr ⟨(blocks D).mpr ⟨U,ui,V,vh,uv⟩,?_⟩
  intro Y part
  obtainₛ A,aa := ⟪a ∈ U | vote_sat_l(F,x,a)⟫
  obtain_dep ⟨B,nb,ub⟩ := ok U ux A aa
  obtainₛ C,bv := ⟪B × V⟫ using pairs
  obtainₛ G,av := ⟪A × V⟫ using pairs
  obtainₛ Q,ng := ⟪n × G⟫ using pairs
  obtainₛ S,ny := ⟪n × Y⟫ using pairs
  have sub : M.MemberSubset G Y := by
    intro c hc
    obtain_dep ⟨a,ha,b,hb,key⟩ := (av c).mp hc
    obtain ⟨au,ax⟩ := (aa a).mp ha
    exact (part c).mpr ⟨(uv c).mpr ⟨a,au,b,hb,key⟩,
      hit a ((left.1 U ui).1 a au) ax b ((right.1 V vh).1 b hb) c key⟩
  exact ⟨S,ny,trans Z (product Z uv bv ub (refl Z V)) (trans Z (assoc Z nb bv av ng)
    (product Z ng ny (refl Z n) (inc Z sub)))⟩

theoremₛ second_frequency (fr : Frequent_d pairs E F n x)
    (hit : ∀ a, M.mem a J → ∀ b, M.mem b K → Vote_d M F x b →
      ∀ c, KPair_d M c a b → Vote_d M T y c) : Frequent_d pairs O T n y := by
  obtain_dep ⟨X,xe,ok⟩ := fr
  obtainₛ W,cut := ⟪D ∈ P | enough_sat_l(T,n,y,D)⟫ using pairs
  refine ⟨W,(read W).mpr ⟨fun _ h => ((cut _).mp h).1,I,left.2.1.2.1,X,xe,?_⟩,
    fun _ h => ((cut _).mp h).2⟩
  intro U ui V vx D uv
  have vh := right.2.1.1 X xe V vx
  refine (cut D).mpr ⟨(blocks D).mpr ⟨U,ui,V,vh,uv⟩,?_⟩
  intro Y part
  obtainₛ A,aa := ⟪b ∈ V | vote_sat_l(F,x,b)⟫
  obtain_dep ⟨B,nb,vb⟩ := ok V vx A aa
  obtainₛ C,ub := ⟪U × B⟫ using pairs
  obtainₛ G,ua := ⟪U × A⟫ using pairs
  obtainₛ Q,ng := ⟪n × G⟫ using pairs
  obtainₛ S,ny := ⟪n × Y⟫ using pairs
  have sub : M.MemberSubset G Y := by
    intro c hc
    obtain_dep ⟨a,ha,b,hb,key⟩ := (ua c).mp hc
    obtain ⟨bv,bx⟩ := (aa b).mp hb
    exact (part c).mpr ⟨(uv c).mpr ⟨a,ha,b,bv,key⟩,
      hit a ((left.1 U ui).1 a ha) b ((right.1 V vh).1 b bv) bx c key⟩
  exact ⟨S,ny,trans Z (product Z uv ub (refl Z U) vb) (trans Z (commute Z nb ub ua ng)
    (product Z ng ny (refl Z n) (inc Z sub)))⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
