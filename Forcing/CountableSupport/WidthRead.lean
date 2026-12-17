import WidthTests

/-! Project a Baire function to the codes of its finite samples.
Every hit on a slalom lifts to an agreement with its test function. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WidthCoding
open Miller
variable {w h E L J H s i t f A y j X k : M.Domain}

variable (M : Structure.{u}) in
set_predicate Sample_d / sample_m (w J H f i t a) in M :=
  ⟪∃ j ∈ w, address_sat_l(J,H,i,t,j) ∧ entry_sat_l(j,a,f)⟫

theoremₛ sample (hw : M.IsOmega w) (p : Plan pairs w J H)
    (fn : M.IsSetFunctionFromTo pairs f w w) (hi : M.mem i w) (hk : M.mem k w) :
    ∃ u, M.IsSetFunctionFromTo pairs u k w ∧
      ∀ t, M.mem t k → ∃ a, Entry_d M t a u ∧ Sample_d M w J H f i t a := by
  let ρ := (((((Definable.nilEnv w).push w).push J).push H).push f).push i
  let φ : BinarySchema 5 := {
    code := closedₛ sample_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel t a : φ.denote ρ t a ↔ Sample_d M w J H f i t a :=
    readₛ sample_sat_l M Z.1 ((ρ.push t).push a)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨u,fu,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := k) (Y := w) (by
    intro t ht
    obtain_dep ⟨j,hj,key⟩ := address Z p hi ((hw.isOrdinal kp).transitive k hk t ht)
    obtain_dep ⟨a,ha,ja⟩ := fn.2.2 j hj
    exact ⟨a,ha,(rel t a).mpr ⟨j,hj,key,ja⟩⟩)
  refine ⟨u,fu,fun t ht => ?_⟩
  obtain_dep ⟨a,ta⟩ := (fu.2.1 t).mp ht
  exact ⟨a,ta,(rel t a).mp (law t a ta)⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Word_d / word_m (w E J H h f i x) in M using I :=
  ⟪∃ k ∈ w, entry_sat_l(i,k,h) ∧ ∃ u, Formula.satisfies_isFunctionFromTo_iff(u,k,w) ∧
    entry_sat_l(u,x,E) ∧ ∀ t ∈ k, ∃ a, entry_sat_l(t,a,u) ∧ sample_sat_l(w,J,H,f,i,t,a)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Project_d / project_m (w E J H h f g) in M using I :=
  ⟪∀ i ∈ w, ∀ x, entry_sat_l(i,x,g) → word_sat_l(w,E,J,H,h,f,i,x)⟫

theoremₛ project_real (hw : M.IsOmega w) (p : Plan pairs w J H) (code : Codes pairs w E)
    (width : M.IsSetFunctionFromTo pairs h w w) (fn : M.IsSetFunctionFromTo pairs f w w) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ Project_d pairs w E J H h f g := by
  obtain_dep ⟨D,space,coding⟩ := code
  let ρ := ((((((Definable.nilEnv w).push w).push E).push J).push H).push h).push f
  let φ : BinarySchema 6 := {
    code := closedₛ word_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i x : φ.denote ρ i x ↔ Word_d pairs w E J H h f i x :=
    readₛ word_sat_l pairs Z.1 ((ρ.push i).push x)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨k,hk,ik⟩ := width.2.2 i hi
    obtain_dep ⟨u,fu,read⟩ := sample Z hw p fn hi hk
    obtain_dep ⟨x,hx,ux⟩ := coding.1.2.2 u ((space u).mpr ⟨k,hk,fu⟩)
    exact ⟨x,hx,(rel i x).mpr ⟨k,hk,ik,u,fu,ux,read⟩⟩)
  exact ⟨g,fg,fun i _ x ix => (rel i x).mp (law i x ix)⟩

/-- A hit on the slalom forces a hit of the two functions at a
strictly later coordinate. This direction is independent of any
growth or positivity assumption on the width. -/
theoremₛ agreement (hw : M.IsOmega w) {g a}
    (enc : Encode_d pairs w E J H h s a) (read : Project_d pairs w E J H h f g)
    (hits : Stem.Matches_d M w s g) : Stem.Matches_d M w a f := by
  intro m hm
  obtain_dep ⟨i,hi,mi,x,_,ix,gx⟩ := hits m hm
  obtain_dep ⟨k,_,ik,u,fu,ux,word⟩ := read i hi x gx
  obtain_dep ⟨t,tk,copy⟩ := enc i hi k ik u fu x ux ix
  obtain_dep ⟨b,tb,j,hj,key,jb⟩ := word t tk
  exact ⟨j,hj,((hw.isOrdinal kp).mem hj).transitive i key.1 m mi,
    b,fu.output_mem_of_pairMember tb,copy j hj key b tb,jb⟩

end WidthCoding

end InfinitaryCombinatorics.CountableSupport
