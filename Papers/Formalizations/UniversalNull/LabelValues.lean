import Formalizations.UniversalNull.OccurrenceHom
import Formalizations.UniversalNull.DenseRead
import Formalizations.UniversalNull.CompleteImage

/-! Injective complete Boolean map from the completion of the label order.
Both its condition values and its generic name use the same rectangles. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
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
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z
open RandomInput Guardrail.Prediction
variable {o ξ η θ r₀ r₁ a₀ a₁ : M.Domain}
local_alias "low" => Below_d M D V D
local_alias "full" => M.IsPowerSetOf
open Compression

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate SampleImage_d / sampleImage_m (T R b C S c K L B V z H F Q t f Y)
    in M using Q₀,L₀,L₀.1 :=
  ⟪occurrences_sat_l(T,R,C,S,H) ∧
    Formula.satisfies_isFunctionFromTo_iff(F,T,B) ∧
    (∀ p U, entry_sat_l(p,U,F) ↔ p ∈ T ∧ eventClosure_sat_l(C,S,H,p,U)) ∧
    (∀ U, entry_sat_l(b,U,F) ↔ Formula.satisfies_extensionalEq_iff_eq(U,C)) ∧
    Formula.satisfies_isPowerSet_iff(Q,T) ∧ Birth.ruleName_sat_l(c,T,C,H,t) ∧
    gn_sat_l(C,S,C,c,T,R,T,Q,t,c) ∧
    BooleanZF.cbh_sat_l(K,L,z,B,V,z,f) ∧
    (∀ U W, entry_sat_l(U,W,f) ↔ U ∈ K ∧ bv_hit_sat_l(C,S,C,c,t,U,W)) ∧
    (∀ U W X, entry_sat_l(U,X,f) → entry_sat_l(W,X,f) → Formula.satisfies_extensionalEq_iff_eq(U,W)) ∧
    (∀ X, X ∈ Y ↔ ∃ U, entry_sat_l(U,X,f)) ∧ old_sat_l(B,V,z,Y)⟫
end

variable (src : Cond_order_d M T R T) (hb : M.mem b T) (top : ∀ t, M.mem t T → ent t b R)
    (dst : Cond_order_d M C S C) (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (reg : Regular_d M C S B V z) (alg : BooleanZF.Cba_d pairs B V z)
    (occ : Occurrences_d M T R C S H)

include src hb top dst hc high reg alg occ in
theoremₛ sample_image (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (dom : ∀ p x, ent p x H → M.mem p T)
    (small : Regular_d M T R K L z) (left : BooleanZF.Cba_d pairs K L z) :
    ∃ F Q t f Y, SampleImage_d zf T R b C S c K L B V z H F Q t f Y := by
  obtain_dep ⟨F,ff,read⟩ := occurrence_map Z dst reg T H
  obtain_dep ⟨t,nt,name⟩ := Birth.name_rules Z hc T H
  obtainₛ Q,power := ⟪𝒫(T)⟫
  have gn := occurrence_name Z src hb top dst hc reg alg occ enum onto dom power name nt
  obtain_dep ⟨f,hom,graph⟩ := induced_hom Z src dst hc high reg alg power gn small left
  have map : fn f K B := hom.function
  obtainₛ Y,ran := ⟪ranₛ(f)⟫
  refine ⟨F,Q,t,f,Y,occ,ff,read,occurrence_top Z dst occ ff read src hb top,power,name,gn,hom,graph,
    ?_,ran,complete_image Z left alg hom ran⟩
  intro U W X ux wx
  obtain ⟨hu,hit⟩ := (graph U X).mp ux
  obtain ⟨hw,hit'⟩ := (graph W X).mp wx
  have ou := (small.1 U).mp hu
  have ow := (small.1 W).mp hw
  have uw := reflect_inclusion Z dst hc high occ enum onto dom name nt ou ow hit hit' (fun _ h => h)
  have wu := reflect_inclusion Z dst hc high occ enum onto dom name nt ow ou hit' hit (fun _ h => h)
  exact Z.1.eq_of_same_members U W (fun x => ⟨uw x,wu x⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
