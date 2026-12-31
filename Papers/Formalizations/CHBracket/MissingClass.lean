import Formalizations.CHBracket.RemainderMap
import Formalizations.CHBracket.PairSentences

/-!
# One missed residue class in the pure membership language

The set of vertices and the residue are chosen before quantifying
over the quotient. Each omitted value is required to exist in the
model. The divisor is the fixed numeral three.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Unordered
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

open YesMetaZFC.SetTheory.Internal

set_predicate Misses_d / misses_m (w d F E A r) in M using I :=
  ⟪∀ q ∈ w, ∃ n ∈ w, Formula.satisfies_isOrdinalDivision_iff(n,d,q,r) ∧
    ¬ takes_sat_l(F,E,A,n)⟫

set_predicate ModThree_d / modThree_m (w k c E) in M using I :=
  ⟪∃ d ∈ w, num0_sat_l[3] (d) ∧
    ∀ F, Formula.satisfies_isFunctionFromTo_iff(F,E,w) →
      ∃ A, A ⊆ c ∧ Formula.satisfies_equinumerous_iff(k,A) ∧
        ∃ r ∈ d, misses_sat_l(w,d,F,E,A,r)⟫

set_predicate MissingClass_d / missingClass_m () bound in M using I :=
  ⟪∃ w k c E, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    nextCard_sat_l(k,c) ∧ space_sat_l(E,c) ∧ modThree_sat_l(w,k,c,E)⟫

def missingClass : Sentence := ⟨missingClass_m,missingClass_m_freeClosed⟩

variable (zf : M.Models ZF) {w k c E : M.Domain}

include zf in
theorem mod_three (hw : M.IsOmega w)
    (thin : ∀ d, M.mem d w → TwoBound_d I d k c E) : ModThree_d I w k c E := by
  obtain ⟨d,num,hd,_,pos,diff⟩ := three zf hw
  refine ⟨d,hd,num,fun F f => ?_⟩
  obtain ⟨G,g,reduce⟩ := remainders I zf hw hd pos f
  obtain ⟨A,s,eq,a,_,b,_,bound⟩ := thin d hd pos G g
  obtain ⟨r,hr,ra,rb⟩ := diff a b
  refine ⟨A,s,eq,r,hr,fun q hq => ?_⟩
  obtain ⟨n,hn,div⟩ := progression I zf hw hd hr hq
  refine ⟨n,hn,div,?_⟩
  rintro ⟨u,hu,h,e⟩
  have t := reduce u hu n hn e q r div
  exact (bound u hu h).elim (fun p => ra (g.1.2 u r a t p)) (fun p => rb (g.1.2 u r b t p))

include zf in
theorem misses_at (h : M.SatisfiesSentence finite) : M.SatisfiesSentence missingClass := by
  let J := canonical zf
  obtain ⟨w,k,c,E,hw,hk,hc,s,b⟩ := (finite_sat_l J zf.1 _).mp ((at_env _ M.nonempty.some).mp h)
  exact (at_env _ M.nonempty.some).mpr ((missingClass_sat_l J zf.1 _).mpr
    ⟨w,k,c,E,hw,hk,hc,s,mod_three J zf hw b⟩)

theorem finite_imp_class : Derives ZF (implies finite missingClass) := by
  apply LargeModels.complete .extensionality
  exact fun _ m => (implication_at _ _).mpr (misses_at m)

end Unordered

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
