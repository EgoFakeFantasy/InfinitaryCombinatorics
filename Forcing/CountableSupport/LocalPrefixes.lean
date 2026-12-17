import LocalBlocks

/-! Finite word coding and coordinatewise decoding on the chosen blocks. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WidthCoding
open YesMetaZFC.SetTheory.Combinatorics
variable {w h k A J E L i j f g s B X v R : M.Domain}

section
variable (M : Structure.{u})
set_predicate PrefixCode_d / prefixCode_m (E f v y) in M :=
  ⟪∃ u, entry_sat_l(u,y,E) ∧ ∀ i ∈ v, ∀ x, entry_sat_l(i,x,f) → entry_sat_l(i,x,u)⟫

set_predicate CodeRun_d / codeRun_m (E L f g) in M :=
  ⟪∀ j v y, entry_sat_l(j,v,L) → entry_sat_l(j,y,g) → PrefixCode_d(E,f,v,y)⟫

private set_predicate PrefixAt_d / prefixAt_m (E L f j y) in M :=
  ⟪∀ v, entry_sat_l(j,v,L) → PrefixCode_d(E,f,v,y)⟫

set_predicate ReadsDigit_d / readsDigit_m (E i x y) in M :=
  ⟪∃ u, entry_sat_l(u,y,E) ∧ entry_sat_l(i,x,u)⟫
end

/-- A finite word is a function. In particular a digit at a fixed
position determines at most one output for each code. -/
theoremₛ unique_digit (code : Codes pairs w E) {x z y}
    (a : ReadsDigit_d M E i x y) (b : ReadsDigit_d M E i z y) : x = z := by
  obtain_dep ⟨D,space,inj⟩ := code
  obtain_dep ⟨u,uy,ix⟩ := a
  obtain_dep ⟨v,vy,iz⟩ := b
  have eq := inj.2 u v y uy vy
  subst v
  obtain_dep ⟨_,_,fn⟩ := (space u).mp (inj.1.input_mem_of_pairMember uy)
  exact fn.1.2 i x z ix iz

theoremₛ code_prefixes (hw : M.IsOmega w) (code : Codes pairs w E)
    (fl : M.IsSetFunctionFromTo pairs L w w) (ff : M.IsSetFunctionFromTo pairs f w w) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ CodeRun_d M E L f g := by
  obtain_dep ⟨D,space,inj⟩ := code
  let ρ := (((Definable.nilEnv w).push E).push L).push f
  let φ : BinarySchema 3 := {
    code := closedₛ prefixAt_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j y : φ.denote ρ j y ↔ PrefixAt_d M E L f j y :=
    readₛ prefixAt_sat_l M Z.1 ((ρ.push j).push y)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro j hj
    obtain_dep ⟨v,hv,jv⟩ := fl.2.2 j hj
    obtainₛ u, cut := ⟪f ↾ v⟫ using pairs
    have fu := cut.isSetFunctionFromTo ff ((hw.isOrdinal kp).transitive.memberSubset hv)
    obtain_dep ⟨y,hy,uy⟩ := inj.1.2.2 u ((space u).mpr ⟨v,hv,fu⟩)
    refine ⟨y,hy,(rel j y).mpr ?_⟩
    intro a ja
    have e := fl.1.2 j v a jv ja
    subst a
    exact ⟨u,uy,fun i hi x ix => (cut.2 i x).mpr ⟨hi,ix⟩⟩)
  exact ⟨g,fg,fun j v y jv jy => (rel j y).mp (law j y jy) v jv⟩

section
variable (M : Structure.{u})
set_predicate Decoded_d / decoded_m (E J s i x) in M :=
  ⟪∃ j, entry_sat_l(i,j,J) ∧ (∃ a, a ∈ j) ∧
      ∃ y, entry_sat_l(j,y,s) ∧ ReadsDigit_d(E,i,x,y)⟫

set_predicate Unpack_d / unpack_m (w E J s r) in M :=
  ⟪∀ i ∈ w, ∀ x ∈ w, entry_sat_l(i,x,r) ↔ Decoded_d(E,J,s,i,x)⟫
end

/-- Select the output relation by separation on ω × ω. -/
theoremₛ unpack (E J s : M.Domain) :
    ∃ r, M.IsSetRelationOn pairs r w ∧ Unpack_d M w E J s r := by
  let ρ := (((Definable.nilEnv w).push E).push J).push s
  let φ : BinarySchema 3 := {
    code := closedₛ decoded_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i x : φ.denote ρ i x ↔ Decoded_d M E J s i x :=
    readₛ decoded_sat_l M Z.1 ((ρ.push i).push x)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨r,graph,law⟩ := ZF.exists_setRelationOn_of_denote zf pairs φ ρ w
  exact ⟨r,graph,fun i hi x hx =>
    (law i x).trans ⟨fun h => (rel i x).mp h.2.2,fun h => ⟨hi,hx,(rel i x).mpr h⟩⟩⟩

end WidthCoding

end InfinitaryCombinatorics.CountableSupport
