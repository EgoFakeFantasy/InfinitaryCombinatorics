import Formalizations.UniversalNull.RandomFibreMap
import Formalizations.UniversalNull.RandomProbability

/-! Recompute the full random probability in the first extension and
transport its exact real codes to the completion of the surviving order. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {Q M' E' I' J' L' U' V' W' Y' : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate RandomFibre_d / randomFibre_m (C S Γ A T P) in M using K₀ :=
  ⟪∃ w X F K R z I L G H f, Formula.satisfies_isOmega_iff(w) ∧ full_sat_l(w,P,A,T) ∧
    survives_sat_l(C,Γ,X) ∧ cond_order_sat_l(X,S,C) ∧ (∃ x, x ∈ X) ∧
    (∀ x ∈ X, ∃ y ∈ A, entry_sat_l(x,y,F)) ∧ (∀ y ∈ A, ∃ x ∈ X, entry_sat_l(x,y,F)) ∧
    (∀ x y, entry_sat_l(x,y,F) → x ∈ X ∧ y ∈ A ∧
      ∀ v, entry_sat_l(x,v,F) → Formula.satisfies_extensionalEq_iff_eq(y,v)) ∧
    Forest.regular_sat_l(A,T,K,R,z) ∧ BooleanZF.cba_sat_l(K,R,z) ∧
    trials_sat_l(w,A,I,L) ∧ panel_sat_l(K,R,z,A,G) ∧ Samples.positive_sat_l(w,K,z,L,G) ∧
    FilterZF.maximal_sat_d(I,H) ∧ L ⊆ H ∧ probability_sat_l(w,K,R,z,f) ∧
    (∀ x r, entry_sat_l(x,r,f) → limit_sat_l(w,H,G,x,r)) ∧ valuedPull_sat_l(w,X,S,C,F,K,R,z,f)⟫

variable {Γ : M.Domain}

theoremₛ pull_random (hw : M.IsOmega w) (random : Full_d pairs w P A T)
    (cut : Survives_d M C Γ X) (ox : Cond_order_d M X S C)
    (map : Dmap_d X S C A T A F) (onto : ∀ y, M.mem y A → ∃ x, ent x y F) :
    RandomFibre_d pairs C S Γ A T P := by
  have oa := random.2.2.1
  obtain_dep ⟨K,R,z,fam,empty,order,alg⟩ := ropen_completion_l zf oa
  have reg : Regular_d M A T K R z := ⟨fam,empty,order⟩
  obtain_dep ⟨I,L,G,H,f,tr,pan,pos,ultra,sub,pr,lim⟩ :=
    randomProbability_in_model Z w P A T K R z hw random reg alg
  obtain_dep ⟨p,pp⟩ := onto P random.2.1.2.1
  refine ⟨w,X,F,K,R,z,I,L,G,H,f,hw,random,cut,ox,⟨p,(map.domain p P pp).1.1⟩,?_,?_,?_,
    reg,alg,tr,pan,pos,ultra,sub,pr,lim,valued_pull Z ox oa map reg alg pr⟩
  · intro x hx
    obtain_dep ⟨y,xy⟩ := map.total x hx (Insertion.proper Z (((cut x).mp hx).1))
    exact ⟨y,(map.domain x y xy).2.1,xy⟩
  · intro y hy
    obtain_dep ⟨x,xy⟩ := onto y hy
    exact ⟨x,(map.domain x y xy).1.1,xy⟩
  exact fun x y xy => ⟨(map.domain x y xy).1.1,(map.domain x y xy).2.1,
    fun v xv => map.functional x y v xy xv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
