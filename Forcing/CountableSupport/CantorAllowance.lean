import CantorBook

/-! Finite slalom budgets and real codes for clopen tests. -/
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
set_predicate Allows_d / allows_m (h i m) in M using J :=
  ⟪∃ j k D A E, Formula.satisfies_isSuccessor_iff(j,i) ∧ entry_sat_l(i,k,h) ∧
    Formula.satisfies_isPowerSet_iff(D,j) ∧ Formula.satisfies_isCartesianProduct_iff(A,k,D) ∧
    Formula.satisfies_isPowerSet_iff(E,m) ∧ Formula.satisfies_cardinalLessOrEqual_iff(A,E)⟫

/-- Reserve enough bits at each position to pay for every entry in
the row. In particular a row of width zero costs nothing. -/
theoremₛ allowances (hw : M.IsOmega w) (fh : M.IsSetFunctionFromTo pairs h w w) :
    ∃ f, M.IsSetFunctionFromTo pairs f w w ∧ ∀ i m, ent i m f → Allows_d pairs h i m := by
  let ρ := (Definable.nilEnv w).push h
  let φ : BinarySchema 1 := {
    code := closedₛ allows_m (.bound 2) (.bound 1) .newest }
  have rel i m : φ.denote ρ i m ↔ Allows_d pairs h i m :=
    readₛ allows_sat_l pairs Z.1 ((ρ.push i).push m)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,read⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨j,s,hj⟩ := hw.1.2 i hi
    obtain_dep ⟨k,hk,ik⟩ := fh.2.2 i hi
    obtainₛ D,d := ⟪𝒫(j)⟫
    obtainₛ A,a := ⟪k × D⟫ using pairs
    obtain_dep ⟨m,hm,am⟩ := ZF.finite_product_l pairs zf hw ⟨k,hk,refl Z k⟩
      (small_words Z hw hj d) a
    obtainₛ E,e := ⟪𝒫(m)⟫
    exact ⟨m,hm,(rel i m).mpr ⟨j,k,D,A,E,s,ik,d,a,e,trans Z am
      (inc Z (fun x hx => (e x).mpr (((hw.isOrdinal kp).mem hm).transitive.memberSubset hx)))⟩⟩)
  exact ⟨f,fn,fun i m im => (rel i m).mp (read i m im)⟩

theoremₛ pay_row (hw : M.IsOmega w) (hj : M.mem j w) (s : M.SuccessorOf j i)
    (fh : M.IsSetFunctionFromTo pairs h w w) (ik : ent i k h)
    (budget : Allows_d pairs h i m) (bound : card I k)
    (tiny : ∀ C, M.mem C I → Tiny_d pairs w m C)
    (cover : ∀ x, M.mem x U → ∃ C, M.mem C I ∧ M.mem x C) : Tiny_d pairs w j U := by
  obtain_dep ⟨l,b,D,A,E,t,ib,d,a,e,ae⟩ := budget
  have eq := s.eq Z.1 t
  have eq' := fh.1.2 i k b ik ib
  subst l b
  obtainₛ J,size := ⟪I × D⟫ using pairs
  have je := trans Z (product Z size a bound (refl Z D)) ae
  refine ⟨D,d,cost_union Z hw ⟨k,fh.output_mem_of_pairMember ik,bound⟩
    (small_words Z hw hj d) size ?_ cover⟩
  intro C hc
  exact reduce Z (cost_at Z (tiny C hc) e) je (fun _ x => x)

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Encode_d / encode_m (w P f E X g) in M using J :=
  ⟪∃ F, test_sat_l(w,P,f,F) ∧ infinitely_sat_l(w,F,X) ∧
    ∀ i C, entry_sat_l(i,C,F) → ∀ a, entry_sat_l(C,a,E) → entry_sat_l(i,a,g)⟫

theoremₛ encode (hw : M.IsOmega w) (power : pow P w) (book' : Book_d M w P B)
    (names : M.IsSetInjectionFromTo pairs E B w) (ff : M.IsSetFunctionFromTo pairs f w w)
    (small : Null_d pairs w P X) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ Encode_d pairs w P f E X g := by
  obtain_dep ⟨F,test,hit⟩ := tests Z hw power small ff
  obtain_dep ⟨_,_,fn⟩ := test.1
  obtainₛ g,fg,read := ⟪i ∈ w ↦ a ∈ w | ∃ C, entry_sat_l(i,C,F) ∧ entry_sat_l(C,a,E)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨C,_,ic⟩ := fn.2.2 i hi
    obtain_dep ⟨a,_,ca⟩ := names.1.2.2 C ((book' C).mpr (test.2 i C ic).1)
    exact ⟨a,C,ic,ca⟩
  case unique =>
    rintro i _ a b ⟨C,ic,ca⟩ ⟨D,id',db⟩
    have eq := fn.1.2 i C D ic id'
    subst D
    exact names.1.1.2 C a b ca db
  case bound =>
    rintro i a _ ⟨C,_,ca⟩
    exact names.1.output_mem_of_pairMember ca
  exact ⟨g,fg,F,test,hit,fun i C ic a ca =>
    (read i a).mpr ⟨fn.input_mem_of_pairMember ic,C,ic,ca⟩⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
