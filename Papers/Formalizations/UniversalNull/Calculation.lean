import Formalizations.UniversalNull.Tests
import Formalizations.UniversalNull.Hulls
import MaximumModel

/-! The simultaneous cardinal calculation, and a conditional transfer of
syntactic consistency. No consistency assumption is added to ZFC. -/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.Forcing.Boolean
open InfinitaryCombinatorics.CountableSupport.Values
variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
variable {w P a k c : M.Domain}

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Envelope_d / envelope_m (w P X B) in M using J :=
  ⟪X ⊆ B ∧ borel_sat_l(w,P,B) ∧ CantorMass.null_sat_l(w,P,B)⟫

/-- The forcing only needs to handle families of Borel sets. -/
set_predicate BorelCut_d / borelCut_m (w P a c) in M using J :=
  ⟪∃ r, Formula.satisfies_isFunctionFromTo_iff(r,P,c) ∧
    ∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,a) →
    (∀ X ∈ F, borel_sat_l(w,P,X) ∧ CantorMass.null_sat_l(w,P,X)) → ∀ t ∈ c,
    ∃ N, CantorMass.null_sat_l(w,P,N) ∧
      ∀ X ∈ F, ∀ x ∈ X, ∀ i, entry_sat_l(x,i,r) → t ∉ i → x ∈ N⟫

set_predicate Window_d / window_m (w P a k c) in M using J :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    Formula.satisfies_isCardinalSuccessor_iff(a,w) ∧ Formula.satisfies_isCardinalSuccessor_iff(k,a) ∧
    Formula.satisfies_isCardinalSuccessor_iff(c,k) ∧ Formula.satisfies_isCardinalOf_iff(c,P)⟫

set_predicate Configuration_d / configuration_m () bound in M using J :=
  ⟪∃ w P a k c, Window_d(w,P,a,k,c) ∧ BorelCut_d(w,P,a,c) ∧
    sample_sat_l(w,P,k) ∧ guard_sat_l(w,P,k) ∧ escape_sat_l(w,a) ∧ belowDom_sat_l(w,k)⟫

set_predicate Separation_d / separation_m () bound in M using J :=
  ⟪∃ w P a k c, Window_d(w,P,a,k,c) ∧ values_sat_l(w,P,a,k,c) ∧
    CantorMass.cof_sat_l(w,P,c) ∧ domAt_sat_l(w,c)⟫

set_predicate Calculation_d / calculation_m () bound in M using J :=
  ⟪Configuration_d() → Separation_d()⟫
end

/-- Uniformize over the *internal* family. Choosing a hull separately in
the metatheory would not give a set on which to use the cut hypothesis. -/
theoremₛ remove_borel_restriction (h : BorelCut_d pairs w P a c) :
    Cut_d pairs w P a c := by
  obtain_dep ⟨r,fr,hull⟩ := h
  refine ⟨r,fr,?_⟩
  intro F bound small t ht
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  let ρ := ((Definable.nilEnv w).push w).push P
  let φ : BinarySchema 2 := {
    code := closedₛ envelope_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X B : φ.denote ρ X B ↔ Envelope_d pairs w P X B :=
    readₛ envelope_sat_l pairs Z.1 ((ρ.push X).push B) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := F) (Y := Q) (by
    intro X hx
    obtain_dep ⟨B,sub,borel,null⟩ := borel_hull Z (small X hx)
    exact ⟨B,(pq B).mpr borel.1,(rel X B).mpr ⟨sub,borel,null⟩⟩)
  obtainₛ R,ran := ⟪ranₛ(G)⟫
  have good B (hb : M.mem B R) : Borel_d pairs w P B ∧ CantorMass.Null_d pairs w P B := by
    obtain_dep ⟨X,e⟩ := (ran B).mp hb
    exact ((rel X B).mp (law X B e)).2
  obtain_dep ⟨N,null,inc⟩ := hull R (CantorMass.trans Z (family_size Z fn ran) bound) good t ht
  refine ⟨N,null,?_⟩
  intro X hx x e
  obtain_dep ⟨B,_,xb⟩ := fn.2.2 X hx
  exact inc B ((ran B).mpr ⟨X,xb⟩) x (((rel X B).mp (law X B xb)).1 x e)

theoremₛ large_cofinality (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (sc : M.IsCardinalSuccessor pairs c k) (cont : M.IsCardinalOf pairs c P)
    (escape : BelowDom_d pairs w k) :
    CantorMass.Cof_d pairs w P c ∧ DomAt_d pairs w c := by
  obtainₛ N,space := ⟪w ⟶ w⟫ using pairs
  obtain_dep ⟨b,d,_,bn,dn,_⟩ := Characteristics.bd_existence Z hw space
  have dom := Iteration.dom_at Z hw dn
  obtain_dep ⟨_,_,_,l,spec,_,_,dl,lc⟩ :=
    Iteration.null_spectrum Z hw power cont (Iteration.bound_at Z hw bn) dom
  have not_small : ¬ M.mem d c := by
    intro dc
    obtain_dep ⟨A,size,sub,hit⟩ := dom.2.1
    obtain_dep ⟨g,hg,no⟩ := escape A
      (CantorMass.trans Z size (ZF.cardinal_succ_bound_l pairs zf sc dc)) sub
    obtain_dep ⟨f,hf,e⟩ := hit g hg
    exact no f hf e
  have eq : l = c := lc.resolve_right fun lt =>
    not_small (dl.elim (fun e => e.symm ▸ lt) (fun h => sc.1.1.transitive l lt d h))
  subst l
  have same : d = c := dl.resolve_right not_small
  exact ⟨spec.2.2.2,same ▸ dom⟩

theoremₛ calculate (h : Configuration_d pairs) : Separation_d pairs := by
  obtain_dep ⟨w,P,a,k,c,base,cuts,sample,guards,miss,escape⟩ := h
  obtain ⟨hw,power,sa,sk,sc,cont⟩ := base
  have inf : M.IsInfiniteCardinal pairs w k :=
    ⟨sk.1,CantorMass.trans Z (CantorMass.inc Z (sa.1.1.transitive.memberSubset sa.2.1))
      (CantorMass.inc Z (sk.1.1.transitive.memberSubset sk.2.1))⟩
  exact ⟨w,P,a,k,c,⟨hw,power,sa,sk,sc,cont⟩,
    reduce Z w P a k c ⟨hw,power,sa,sk,sc,cont,trace_of_cuts Z hw inf sc (remove_borel_restriction Z cuts),
      detect_of_samples Z sample,ordinary_guard Z guards,ordinary_break Z hw power sa.1.1 miss⟩,
    large_cofinality Z hw power sc cont escape⟩

def configuration : Sentence := ⟨configuration_m,configuration_m_freeClosed⟩
def separation : Sentence := ⟨separation_m,separation_m_freeClosed⟩
def calculation : Sentence := ⟨calculation_m,calculation_m_freeClosed⟩

theoremₛ derives_calculation : Derives ZFC calculation := by
  apply Iteration.derive
  intro N z η
  exact (calculation_sat_l (pairing z) z.1 η).mpr (calculate z)

include Z in
theoremₛ read_calculation (η : Env M 0) (h : Formula.satisfies η configuration.formula) :
    Formula.satisfies η separation.formula ∧ Formula.satisfies η configuration.formula :=
  ⟨(separation_sat_l pairs Z.1 η).mpr (calculate Z ((configuration_sat_l pairs Z.1 η).mp h)),h⟩

theoremₛ consistency_transfer (h : Consistent (Values.withSentence configuration)) :
    Consistent (Values.withSentence separation) := by
  obtain_dep ⟨N,n,_⟩ := DiagramCodes.ground_of_consistency h
  have z : N.Models ZFC := ⟨n.1,fun s hs => n.2 s (.inl hs)⟩
  have result : N.Models (Values.withSentence separation) := by
    refine ⟨n.1,fun s hs => ?_⟩
    rcases hs with ax | rfl
    · exact z.2 s ax
    have sat := n.2 configuration (.inr rfl)
    rw [Structure.satisfiesSentence_iff] at sat ⊢
    exact fun f => Iteration.read_small (a := configuration) (b := separation)
      (c := configuration) read_calculation z ⟨Fin.elim0,f⟩ (sat f)
  exact FirstOrderSemantics.consistent_l result

end InfinitaryCombinatorics.Formalizations.UniversalNull
