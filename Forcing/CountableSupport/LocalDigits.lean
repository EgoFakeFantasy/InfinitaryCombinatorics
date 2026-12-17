import LocalPrefixes

/-! Bounds and capture for decoded slots. -/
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

/-- At a given digit, the number of decoded values is bounded by the
number of codes, even when some codes have no such digit. -/
theoremₛ digit_bound (code : Codes pairs w E) (i : M.Domain)
    (covered : ∀ x, M.mem x X → ∃ y, M.mem y B ∧ ReadsDigit_d M E i x y) :
    M.CardinalLessOrEqual pairs X B := by
  let ρ := ((Definable.nilEnv w).push E).push i
  let φ : BinarySchema 2 := {
    code := closedₛ readsDigit_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x y : φ.denote ρ x y ↔ ReadsDigit_d M E i x y :=
    readₛ readsDigit_sat_l M Z.1 ((ρ.push x).push y)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨D,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := B) (by
    intro x hx
    obtain_dep ⟨y,hy,hit⟩ := covered x hx
    exact ⟨y,hy,(rel x y).mpr hit⟩)
  exact ⟨D,fn,fun x z y xy zy => unique_digit Z code
    ((rel x y).mp (law x y xy)) ((rel z y).mp (law z y zy))⟩

/-- Block zero contributes no values. Every other output slot
injects into the input slot and thence into the required width. -/
theoremₛ bounded_unpack (hw : M.IsOmega w) (code : Codes pairs w E)
    (plan : Blocks pairs w h k L J) (fh : M.IsSetFunctionFromTo pairs h w w)
    (slots : Bounded pairs w k s) {r} (read : Unpack_d M w E J s r) :
    Bounded pairs w h r := by
  intro i hi
  obtain_dep ⟨b,hb,ib⟩ := fh.2.2 i hi
  obtain_dep ⟨j,hj,ij⟩ := plan.index.2.2 i hi
  obtainₛ D, test := ⟪x ∈ w | entry_sat_l(i,x,r)⟫
  have at_j x (hx : M.mem x D) :
      (∃ a, M.mem a j) ∧ ∃ y, Entry_d M j y s ∧ ReadsDigit_d M E i x y := by
    obtain ⟨xw,ix⟩ := (test x).mp hx
    obtain_dep ⟨l,il,ne,y,jy,hit⟩ := (read i hi x xw).mp ix
    have eq := plan.index.1.2 i j l ij il
    subst l
    exact ⟨ne,y,jy,hit⟩
  refine ⟨b,hb,ib,D,?_,fun x xw ix => (test x).mpr ⟨xw,ix⟩⟩
  by_cases nonempty : ∃ a, M.mem a j
  · obtain_dep ⟨d,_,jd,B,⟨e,he⟩,contains⟩ := slots j hj
    have cap : M.CardinalLessOrEqual pairs D B := by
      apply digit_bound Z code i
      intro x hx
      obtain_dep ⟨y,jy,u,uy,ix⟩ := (at_j x hx).2
      obtain_dep ⟨_,_,ce⟩ := code
      exact ⟨y,contains y (ce.1.output_mem_of_pairMember uy) jy,u,uy,ix⟩
    obtain_dep ⟨l,hl⟩ := cap
    obtain_dep ⟨a,ha⟩ := ZF.exists_compositionInjection zf pairs hl he
    obtain_dep ⟨q,hq⟩ := ZF.exists_inclusionInjection zf pairs
      (((hw.isOrdinal kp).mem hb).transitive.memberSubset (plan.room i j b d ij nonempty ib jd))
    exact ZF.exists_compositionInjection zf pairs ha hq
  exact ZF.exists_inclusionInjection zf pairs (fun x hx => (nonempty (at_j x hx).1).elim)

/-- Usual eventual capture on internal graphs. -/
def Captures (M : Structure.{u}) (w f s : M.Domain) : Prop :=
  ∃ t, M.mem t w ∧ ∀ i, M.mem i w → ¬ M.mem i t → ∀ x, M.mem x w →
    Entry_d M i x f → Entry_d M i x s

theoremₛ capture_unpack (hw : M.IsOmega w) (plan : Blocks pairs w h k L J)
    (fg : M.IsSetFunctionFromTo pairs g w w) {r}
    (encoded : CodeRun_d M E L f g) (read : Unpack_d M w E J s r)
    (hit : Captures M w g s) : Captures M w f r := by
  obtain_dep ⟨t,ht,all⟩ := hit
  obtain_dep ⟨n,hn,later⟩ := plan.later t ht
  refine ⟨n,hn,?_⟩
  intro i hi late x hx ix
  obtain_dep ⟨j,hj,ij⟩ := plan.index.2.2 i hi
  obtain_dep ⟨v,_,jv⟩ := plan.lengths.2.2 j hj
  obtain_dep ⟨y,hy,jy⟩ := fg.2.2 j hj
  obtain_dep ⟨u,uy,pref⟩ := encoded j v y jv jy
  have tj := later i j ij late
  have njt : ¬ M.mem j t := fun jt => KP.mem_irrefl_d kp j
    (((hw.isOrdinal kp).mem hj).transitive t tj j jt)
  exact (read i hi x hx).mpr ⟨j,ij,⟨t,tj⟩,y,all j hj njt y hy jy,u,uy,
    pref i (plan.covered i j v ij jv) x ix⟩

end WidthCoding

end InfinitaryCombinatorics.CountableSupport
