import Formalizations.UniversalNull.ScatterFamily

/-! The same two indexed statements now yield strict inequality
between the least cardinalities of actual internal families. The
index set itself need not be an ordinal. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "card" => M.CardinalLessOrEqual pairs

variable {w P C E D L A z o d t X Y F I G H N K B a b i j k W R : M.Domain}

theoremₛ internal_additivity (s : StrictWindow_d M w P C E D L A z o d t I F)
    (cells : HasCells M w P C) : CardinalGap_d pairs := by
  obtain ⟨win,scale,prob,fair,br,closed⟩ := s
  obtain_dep ⟨N,K,g⟩ := collect_ideals Z w P C E D L A z o d t
  obtain_dep ⟨H,h,bad⟩ := ordinary_internal_bad Z g br
  obtain_dep ⟨G,fail⟩ := bad_singletons Z g win cells prob bad
  obtain_dep ⟨a,ma⟩ := least_bad_exists Z bad
  obtain_dep ⟨b,mb⟩ := least_bad_exists Z fail
  refine ⟨w,P,C,E,D,L,A,z,o,d,t,N,K,a,b,win,scale,prob,fair,g,ma,mb,?_⟩
  have le := least_bad_bound Z ma h bad
  suffices ¬ M.MemberSubset b a by
    rcases KP.ordinal_trichotomy_l kp ma.1.1 mb.1.1 with e|lt|gt
    · subst b
      exact (this (fun _ h => h)).elim
    · exact lt
    exact (this (ma.1.1.transitive.memberSubset gt)).elim
  intro ba
  obtain_dep ⟨Y,q,n⟩ := mb.2.1
  exact internal_closed Z g win cells closed
    (CantorMass.trans Z q (CantorMass.trans Z (CantorMass.inc Z ba) le)) n

section
variable (M : Structure.{u})

set_predicate Cells_d / cells_m (w P C) in M :=
  ⟪∀ k ∈ w, ∀ x ∈ P, ∃ W ∈ C, x ∈ W ∧ ThinCell_d(k,W)⟫

set_predicate WithCells_d / withCells_m () bound in M :=
  ⟪∃ w P C E D L A z o d t I F, StrictWindow_d(w,P,C,E,D,L,A,z,o,d,t,I,F) ∧
    Cells_d(w,P,C)⟫
end

def withCells : Sentence := ⟨withCells_m,withCells_m_freeClosed⟩

theoremₛ read_internal_additivity (h : WithCells_d M) : CardinalGap_d pairs := by
  obtain_dep ⟨w,P,C,E,D,L,A,z,o,d,t,I,F,s,c⟩ := h
  exact internal_additivity Z s c


/-- The deduction from the indexed form to the two cardinal minima is
in the original object calculus. It does not prove either premise by itself. -/
def cardinalReduction : Sentence :=
  ⟨.imp withCells_m cardinalGap_m,withCells_m_freeClosed,cardinalGap_m_freeClosed⟩

theoremₛ derives_cardinalReduction : Derives ZFC cardinalReduction := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env N 0 := ⟨Fin.elim0,f⟩
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact (Formula.satisfies_imp_iff ρ withCells_m cardinalGap_m).mpr fun h =>
    (cardinalGap_sat_l J z.1 ρ).mpr (read_internal_additivity z ((withCells_sat_l N z.1 ρ).mp h))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
