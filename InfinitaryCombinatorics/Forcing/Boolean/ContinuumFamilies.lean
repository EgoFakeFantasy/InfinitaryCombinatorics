import InfinitaryCombinatorics.Forcing.Boolean.IndependentMinima
import InfinitaryCombinatorics.Forcing.Boolean.IterationForcing
import InfinitaryCombinatorics.Forcing.Boolean.FamilyModels
import InfinitaryCombinatorics.Forcing.Boolean.IndependentModels

/-! Four additional minima from maximal bounding. Neither regularity
of the continuum nor any assumption about the ground is used. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

namespace Iteration

variable {M : Structure.{1}} (Z : M.Models ZFC) {w k c P F : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
include Z hw

theoremₛ continuum_large (power : M.IsPowerSetOf P w) (size : M.IsCardinalOf pairs c P) :
    M.mem w c := by
  have cant := ZF.cardinalLess_powerSet zf pairs power
  obtain_dep ⟨f,hf⟩ := size.2.symm zf pairs
  suffices ¬ M.MemberSubset c w by
    rcases KP.ordinal_trichotomy_l kp (hw.isOrdinal kp) size.1.1 with eq | wc | cw
    · subst c
      exact (this (fun _ h => h)).elim
    · exact wc
    exact (this ((hw.isOrdinal kp).transitive.memberSubset cw)).elim
  intro cw
  obtain_dep ⟨g,hg⟩ := ZF.exists_inclusionInjection zf pairs cw
  exact cant.2 (ZF.equinumerous_of_cardinalLessOrEqual zf pairs cant.1
    (ZF.exists_compositionInjection zf pairs hf.1 hg))

theoremₛ reaping_large (reap : ReapingAt_d pairs w c) : M.mem w c := by
  obtain_dep ⟨a,one⟩ := ZF.exists_hartogsNumber zf pairs w
  suffices ¬ M.MemberSubset c w by
    rcases KP.ordinal_trichotomy_l kp (hw.isOrdinal kp) reap.1.1 with eq | wc | cw
    · subst c
      exact (this (fun _ h => h)).elim
    · exact wc
    exact (this ((hw.isOrdinal kp).transitive.memberSubset cw)).elim
  intro sub
  obtain_dep ⟨A,⟨f,hf⟩,h⟩ := reap.2.1
  obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection zf pairs sub
  have wa := (one.2 w (hw.isOrdinal kp)).mpr (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
  exact reaping_lower Z hw one.1 (countable_bounds Z hw one) wa
    (ZF.exists_compositionInjection zf pairs hf hj) ((reaping_iff Z hw A).mp h)

theoremₛ least_of_bound (b : BoundAt_d pairs w c) : UnbLeast_d pairs w c := by
  obtain_dep ⟨card,⟨A,small,good⟩,low⟩ := b
  refine ⟨card,⟨A,small,(unbounded_iff Z hw A).mp good⟩,?_⟩
  intro μ lt X cap h
  obtain_dep ⟨g,fn,all⟩ := low μ lt X cap h.1
  obtain_dep ⟨f,hf,esc⟩ := h.2 g fn
  exact esc ((leStar_iff Z hw (h.1 f hf) fn).mp (all f hf))

/-- Every base of a free ultrafilter is a reaping family.
The lower bound uses the later-point selectors. -/
theoremₛ reaping_of_bound (power : M.IsPowerSetOf P w) (size : M.IsCardinalOf pairs c P)
    (ub : UnbLeast_d pairs w c) : ReapingAt_d pairs w c := by
  obtain_dep ⟨A,cap,base⟩ := power_ultra Z hw power size
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  have reap : Reaping_d M w A := by
    refine ⟨base.1,fun s hs => ?_⟩
    obtain_dep ⟨a,ha,dec⟩ := base.2.2 s hs
    refine ⟨a,ha,fun cuts => ?_⟩
    rcases dec with yes | no
    · obtain_dep ⟨n,hn,_,na,ns⟩ := cuts.2 o ho
      exact ns (yes n hn na)
    obtain_dep ⟨n,hn,_,na,ns⟩ := cuts.1 o ho
    exact no n hn na ns
  apply reaping_at Z hw
  refine ⟨size.1,⟨A,cap,(reaping_iff Z hw A).mp reap⟩,?_⟩
  intro μ lt X small h
  obtain_dep ⟨B,tiny,unb⟩ := unbounded_of_reaping Z hw (size.1.1.mem lt) small h
  exact ub.2.2 μ lt B tiny unb

theoremₛ families_of_bound (power : M.IsPowerSetOf P w) (size : M.IsCardinalOf pairs c P)
    (b : BoundAt_d pairs w c) :
    ReapingAt_d pairs w c ∧ UltraAt_d pairs w c ∧ IndepAt_d pairs w c ∧ ADAt_d pairs w c := by
  have ub := least_of_bound Z hw b
  have reap := reaping_of_bound Z hw power size ub
  exact ⟨reap,ultra_at Z hw reap (power_ultra Z hw power size),
    indep_at Z hw power size (continuum_large Z hw power size) reap,
    mad_at Z hw (mad_least_of_unbounded Z hw power size ub)⟩

end Iteration

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate IndependentBounds_d / independentBounds_m () bound in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) →
    (∀ F, free_sat_l(w,F) → ∃ A, F ⊆ A ∧ maxFree_sat_l(w,A)) ∧
    (∀ r, reapingAt_sat_l(w,r) → ∀ μ ∈ r, ∀ F,
      Formula.satisfies_cardinalLessOrEqual_iff(F,μ) → free_sat_l(w,F) →
      ∃ s, s ⊆ w ∧ splitCells_sat_l(w,F,s))⟫

set_predicate FamiliesAt_d / familiesAt_m (w c) in M using I :=
  ⟪reapingAt_sat_l(w,c) ∧ ultraAt_sat_l(w,c) ∧ indepAt_sat_l(w,c) ∧ adAt_sat_l(w,c)⟫

set_predicate HighBound_d / highBound_m () bound in M using I :=
  ⟪∀ w c P, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isCardinalOf_iff(c,P) → boundAt_sat_l(w,c) → familiesAt_sat_l(w,c)⟫

set_predicate HighReaping_d / highReaping_m () bound in M using I :=
  ⟪∀ w c P, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isCardinalOf_iff(c,P) → reapingAt_sat_l(w,c) →
    ultraAt_sat_l(w,c) ∧ indepAt_sat_l(w,c)⟫

set_predicate LargeTwo_d / largeTwo_m () bound in M using I :=
  ⟪∃ w k c P, longDom_sat_l(w,k,c,P) ∧ nextCard_sat_l(k,c) ∧
    boundAt_sat_l(w,c) ∧ familiesAt_sat_l(w,c)⟫

end

def independentBounds : Sentence := ⟨independentBounds_m,independentBounds_m_freeClosed⟩
def highBound : Sentence := ⟨highBound_m,highBound_m_freeClosed⟩
def highReaping : Sentence := ⟨highReaping_m,highReaping_m_freeClosed⟩
def largeTwo : Sentence := ⟨largeTwo_m,largeTwo_m_freeClosed⟩

/-- Witness form of 𝔯 ≤ 𝔦 ≤ 𝔠. The first clause extends arbitrary
independent families, and the second supplies an actual new splitter. -/
theoremₛ derives_independentBounds : Derives ZFC independentBounds := by
  apply Iteration.derive
  intro N z η
  apply (independentBounds_sat_l (pairing z) z.1 η).mpr
  intro w hw
  obtainₛ P, py := ⟪𝒫(w)⟫
  constructor
  · intro F free
    obtain_dep ⟨A,fa,_,a⟩ := Iteration.extend_free z hw py free
    exact ⟨A,fa,a⟩
  intro r reap μ lt F size free
  exact Iteration.split_cells_below z hw py (Iteration.reaping_large z hw reap) reap lt size free

/-- 𝔯 = 𝔠 implies 𝔲 = 𝔦 = 𝔠, without a hypothesis on 𝔟. -/
theoremₛ derives_highReaping : Derives ZFC highReaping := by
  apply Iteration.derive
  intro N z η
  apply (highReaping_sat_l (pairing z) z.1 η).mpr
  intro w c P hw power size reap
  exact ⟨Iteration.ultra_at z hw reap (Iteration.power_ultra z hw power size),
    Iteration.indep_at z hw power size (Iteration.continuum_large z hw power size) reap⟩

/-- 𝔟 = 𝔠 implies 𝔯 = 𝔲 = 𝔦 = 𝔞 = 𝔠. -/
theoremₛ derives_highBound : Derives ZFC highBound := by
  apply Iteration.derive
  intro N z η
  apply (highBound_sat_l (pairing z) z.1 η).mpr
  intro w c P hw power size
  exact Iteration.families_of_bound z hw power size

end InfinitaryCombinatorics.Forcing.Boolean
