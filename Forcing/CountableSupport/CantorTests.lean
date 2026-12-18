import CantorHits

/-! Prescribed clopen tests for null sets of Cantor space. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Test_d / test_m (w P f F) in M using J :=
  ⟪(∃ Q, Formula.satisfies_isPowerSet_iff(Q,P) ∧ Formula.satisfies_isFunctionFromTo_iff(F,w,Q)) ∧
    ∀ i U, entry_sat_l(i,U,F) → clopen_sat_l(w,P,U) ∧
      ∀ k, entry_sat_l(i,k,f) → tiny_sat_l(w,k,U)⟫

variable (M : Structure.{u}) in
set_predicate Payment_d / payment_m (w P H i C) in M :=
  ⟪∃ j R S, Formula.satisfies_isSuccessor_iff(j,i) ∧ entry_sat_l(i,R,H) ∧
    entry_sat_l(j,S,H) ∧ move_sat_l(w,P,i,R,S,C)⟫

variable (M : Structure.{u}) in
set_predicate Infinitely_d / infinitely_m (w F X) in M :=
  ⟪∀ x ∈ X, ∀ k ∈ w, tail_sat_l(w,F,k,x)⟫

/-- A clopen limsup cover with any prescribed sequence of precision
exponents. Neither monotonicity nor divergence is needed here. -/
theoremₛ tests (hw : M.IsOmega w) (power : pow P w) (small : Null_d pairs w P X)
    (ff : M.IsSetFunctionFromTo pairs f w w) :
    ∃ F, Test_d pairs w P f F ∧ Infinitely_d M w F X := by
  obtainₛ Q,qp := ⟪𝒫(P)⟫
  obtain_dep ⟨H,fn,good,next⟩ := residuals Z hw power small ff qp
  let ρ := (((Definable.nilEnv w).push w).push P).push H
  let φ : BinarySchema 3 := {
    code := closedₛ payment_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i C : φ.denote ρ i C ↔ Payment_d M w P H i C :=
    readₛ payment_sat_l M Z.1 ((ρ.push i).push C)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,ff',law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := Q) (by
    intro i hi
    obtain_dep ⟨j,s,hj⟩ := hw.1.2 i hi
    obtain_dep ⟨R,_,ir⟩ := fn.2.2 i hi
    obtain_dep ⟨S,_,js⟩ := fn.2.2 j hj
    obtain_dep ⟨C,mv⟩ := next i j R S s ir js
    refine ⟨C,(qp C).mpr ?_,(rel i C).mpr ⟨j,R,S,s,ir,js,mv⟩⟩
    obtain_dep ⟨b,hb,_,layerC,_⟩ := mv
    exact (clopen_layer hb layerC).1)
  have read i C (ic : ent i C F) := (rel i C).mp (law i C ic)
  refine ⟨F,⟨⟨Q,qp,ff'⟩,?_⟩,?_⟩
  · intro i C ic
    obtain_dep ⟨_,R,_,_,ir,_,b,hb,_,layerC,_⟩ := read i C ic
    have cl := clopen_layer hb layerC
    exact ⟨cl,fun k ik => (good i (fn.input_mem_of_pairMember ir) R ir).2.2 k ik C cl
      (layer_sub layerC)⟩
  intro x hx k hk
  refine hits Z hw (small.1 x hx) fn
    (fun i hi R ir => ⟨(good i hi R ir).1,(good i hi R ir).2.1 x hx⟩) ?_ hk
  intro i j R S s ir js
  obtain_dep ⟨C,_,ic⟩ := ff'.2.2 i (fn.input_mem_of_pairMember ir)
  obtain_dep ⟨l,U,V,t,iu,lv,mv⟩ := read i C ic
  have eq := s.eq Z.1 t
  subst l
  have ru := fn.1.2 i R U ir iu
  have sv := fn.1.2 j S V js lv
  subst U V
  exact ⟨C,ic,mv⟩

theoremₛ test_null (hw : M.IsOmega w) (power : pow P w)
    (ff : M.IsSetFunctionFromTo pairs f w w)
    (large : ∀ i k, ent i k f → M.mem i k)
    (test : Test_d pairs w P f F) (sub : M.MemberSubset X P)
    (often : Infinitely_d M w F X) : Null_d pairs w P X := by
  obtain_dep ⟨_,_,fn⟩ := test.1
  refine limsup_null Z hw power (F := F)
    ⟨fun i U V _ => fn.1.2 i U V,fun i U _ iu => open_of_clopen (test.2 i U iu).1,?_⟩ sub often
  intro i l U hi s _ iu C _ cu
  obtain_dep ⟨k,hk,ik⟩ := ff.2.2 i hi
  apply soften Z ((test.2 i U iu).2 k ik) _ cu
  intro x hx
  rcases (s x).mp hx with xi | eq
  · exact ((hw.isOrdinal kp).mem hk).transitive i (large i k ik) x xi
  exact (Z.1.eq_of_same_members x i eq).symm ▸ large i k ik

end CantorMass
end InfinitaryCombinatorics.CountableSupport
