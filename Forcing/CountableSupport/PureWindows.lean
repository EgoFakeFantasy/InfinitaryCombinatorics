import SplittingUpper
import SlalomBudget

/-! Arbitrary finite costs against arbitrarily slow positive divergent widths. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Window_d / window_m (w h G j d) in M using I :=
  ⟪j ⊆ d ∧ ∀ l Y, Formula.satisfies_isSuccessor_iff(l,j) → entry_sat_l(l,Y,G) →
    ∀ i ∈ w, i ∉ d → ∀ k, entry_sat_l(i,k,h) → Formula.satisfies_cardinalLessOrEqual_iff(Y,k)⟫

/-- Stage j uses a finite index set G(j) of possible answers. Allow
arbitrary growth in its size, starting with at most one possibility. -/
structure Costs (I : kpair_convention_l.Interpretation M) (w G : M.Domain) : Prop where
  total : ∀ j, M.mem j w → ∃ Y, Entry_d M j Y G
  unique : ∀ j X Y, Entry_d M j X G → Entry_d M j Y G → X = Y
  finite : ∀ j Y, Entry_d M j Y G → Finite_d I w Y
  first : ∀ j Y, (∀ x, ¬ M.mem x j) → Entry_d M j Y G → ∀ x y, M.mem x Y → M.mem y Y → x = y

/-- Choose each stage's reading length so that the index set of the
next stage fits at every as yet uncovered coordinate. -/
theoremₛ windows (hw : M.IsOmega w) (width : Budget_d pairs w h) (cost : Costs pairs w G) :
    ∃ F, M.IsSetFunctionFromTo pairs F w w ∧ ∀ i k, Entry_d M i k h →
      ∃ j d Y, M.mem j w ∧ Entry_d M j d F ∧ M.mem i d ∧ Entry_d M j Y G ∧
        M.CardinalLessOrEqual pairs Y k := by
  let ρ := (((Definable.nilEnv w).push w).push h).push G
  let φ : BinarySchema 3 := {
    code := closedₛ window_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j d : φ.denote ρ j d ↔ Window_d pairs w h G j d :=
    readₛ window_sat_l pairs Z.1 ((ρ.push j).push d)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro j hj
    obtain_dep ⟨l,sl,hl⟩ := hw.1.2 j hj
    obtain_dep ⟨Y,ly⟩ := cost.total l hl
    obtain_dep ⟨m,hm,e,inj⟩ := cost.finite l Y ly
    obtain_dep ⟨n,hn,late⟩ := width.2 m hm
    obtain_dep ⟨d,hd,jd,nd⟩ := above_two Z hw hj hn
    have ord := hw.isOrdinal kp
    refine ⟨d,hd,(rel j d).mpr ⟨(ord.mem hd).transitive.memberSubset jd,?_⟩⟩
    intro r X sr rx i hi id k ik
    have eq := sr.eq Z.1 sl
    subst r
    have same := cost.unique l X Y rx ly
    subst X
    obtain_dep ⟨b,hb,ib,mb⟩ := late i hi (fun h => id ((ord.mem hd).transitive n nd i h))
    obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection zf pairs ((ord.mem hb).transitive.memberSubset mb)
    exact width.1.1.1.2 i b k ib ik ▸ ZF.exists_compositionInjection zf pairs inj hf)
  have win j d jd := (rel j d).mp (law j d jd)
  refine ⟨F,fn,?_⟩
  intro i k ik
  have hi := width.1.1.input_mem_of_pairMember ik
  obtainₛ C,cut := ⟪j ∈ w | ∃ d, entry_sat_l(j,d,F) ∧ i ∈ d⟫
  obtain_dep ⟨l,sl,hl⟩ := hw.1.2 i hi
  obtain_dep ⟨b,_,lb⟩ := fn.2.2 l hl
  have some := (cut l).mpr ⟨hl,b,lb,(win l b lb).1 i sl.predecessor_mem⟩
  obtain_dep ⟨j,hc,least⟩ := KP.mem_minimal_exists_d kp ⟨l,some⟩
  obtain_dep ⟨hj,d,jd,id'⟩ := (cut j).mp hc
  obtain_dep ⟨Y,jy⟩ := cost.total j hj
  refine ⟨j,d,Y,hj,jd,id',jy,?_⟩
  by_cases nz : ∃ x, M.mem x j
  · obtain_dep ⟨r,hr,rj⟩ := hw.exists_predecessor_of_mem_of_nonempty zf hj nz
    obtain_dep ⟨s,_,rs⟩ := fn.2.2 r hr
    exact (win r s rs).2 j Y rj jy i hi (fun is' =>
      least r ((cut r).mpr ⟨hr,s,rs,is'⟩) rj.predecessor_mem) k ik
  obtain_dep ⟨x,hx⟩ := width.1.2 i k ik
  obtain_dep ⟨f,hf,_⟩ := ZF.exists_constantFunction zf pairs (source := Y) hx
  exact ⟨f,hf,fun a b _ ax bx => cost.first j Y (fun s hs => nz ⟨s,hs⟩) jy a b
    (hf.input_mem_of_pairMember ax) (hf.input_mem_of_pairMember bx)⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport
