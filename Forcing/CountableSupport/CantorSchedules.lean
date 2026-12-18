import CantorExceptions

/-! One uniform slalom width for the exceptional columns of all clopens. -/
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
set_predicate Scale_d / scale_m (i l) in M using J :=
  ⟪∃ k T S R, Formula.satisfies_isSuccessor_iff(k,i) ∧
    Formula.satisfies_isPowerSet_iff(T,k) ∧ Formula.satisfies_isCartesianProduct_iff(S,T,T) ∧
    Formula.satisfies_isCartesianProduct_iff(R,k,S) ∧ Formula.satisfies_cardinalLessOrEqual_iff(R,l)⟫

/-- One fixed width suffices for all null sets. At row i we take up
to k = i+1 clopen tests with at most 4^k exceptions each. -/
theoremₛ schedule (hw : M.IsOmega w) :
    ∃ h, M.IsSetFunctionFromTo pairs h w w ∧ ∀ i l, ent i l h → Scale_d pairs i l := by
  let ρ := Definable.nilEnv w
  let φ : BinarySchema 0 := { code := closedₛ scale_m (.bound 1) .newest }
  have rel i l : φ.denote ρ i l ↔ Scale_d pairs i l :=
    readₛ scale_sat_l pairs Z.1 ((ρ.push i).push l) (.bound 1) .newest
  obtain_dep ⟨h,fh,read⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨k,t,hk⟩ := hw.1.2 i hi
    obtainₛ T,bits := ⟪𝒫(k)⟫
    obtainₛ S,size := ⟪T × T⟫ using pairs
    obtainₛ R,bound := ⟪k × S⟫ using pairs
    have ft := small_words Z hw hk bits
    obtain_dep ⟨l,hl,rl⟩ := ZF.finite_product_l pairs zf hw ⟨k,hk,refl Z k⟩
      (ZF.finite_product_l pairs zf hw ft ft size) bound
    exact ⟨l,hl,(rel i l).mpr ⟨k,T,S,R,t,bits,size,bound,rl⟩⟩)
  exact ⟨h,fh,fun i l il => (rel i l).mp (read i l il)⟩

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Reject_d / reject_m (w P U E F k a j) in M using J :=
  ⟪∃ C, entry_sat_l(C,a,F) ∧ (∃ d ∈ k, heavy_sat_l(w,P,U,C,d)) ∧ bad_sat_l(w,P,U,C,E,k,j)⟫

set_predicate List_d / list_m (w P U E F i j) in M using J :=
  ⟪∃ k, Formula.satisfies_isSuccessor_iff(k,i) ∧ ∃ a ∈ k, Reject_d(w,P,U,E,F,k,a,j)⟫
end

theoremₛ slot_size (hw : M.IsOmega w) (power : pow P w) (g : Grid pairs w E)
    (dict : Book_d M w P B) (names : M.IsSetInjectionFromTo pairs F B w)
    (hi : M.mem i w) (scale : Scale_d pairs i l)
    (sub : M.MemberSubset X w) (bad : ∀ j, M.mem j X → List_d pairs w P U E F i j) :
    card X l := by
  obtain_dep ⟨k,T,S,R,t,bits,size,bound,rl⟩ := scale
  obtain_dep ⟨m,s,hm⟩ := hw.1.2 i hi
  have eq := t.eq Z.1 s
  subst m
  obtainₛ H,graph,read := ⟪a,j ∈ w | reject_sat_l(w,P,U,E,F,k,a,j)⟫ using pairs
  obtain_dep ⟨K,_,sep,part⟩ := tags Z bound
  refine trans Z (pieces Z (I := k) (H := H) (K := K) ?_
    (fun a b y _ _ _ => sep a b y) ?_) rl
  · intro j hj
    obtain_dep ⟨n,r,a,ha,exc⟩ := bad j hj
    have e := t.eq Z.1 r
    subst n
    exact ⟨a,ha,(read a j).mpr ⟨(hw.isOrdinal kp).transitive k hm a ha,sub j hj,exc⟩⟩
  intro a ha A Y ra ry
  refine trans Z ?_ (part a ha Y ry).1
  by_cases ne : ∃ j, M.mem j A
  case neg => exact inc Z (fun j h => (ne ⟨j,h⟩).elim)
  obtain_dep ⟨j,hj⟩ := ne
  have row j (h : M.mem j A) := ((read a j).mp ((ra j).mp h).2).2.2
  obtain_dep ⟨C,ca,⟨d,dk,heavy⟩,_⟩ := row j hj
  have cl := (dict C).mp (names.1.input_mem_of_pairMember ca)
  refine exceptions Z hw power g hm dk cl heavy bits size (fun y h => sub y ((ra y).mp h).1) ?_
  intro y hy
  obtain_dep ⟨D,da,_,exc⟩ := row y hy
  exact names.2 D C a da ca ▸ exc

end CantorMass
end InfinitaryCombinatorics.CountableSupport
