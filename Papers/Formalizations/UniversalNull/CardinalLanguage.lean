import DenseSpectrum
import CantorBlocks
import Formalizations.UniversalNull.ScaleLanguage
import Formalizations.UniversalNull.OuterLanguage

/-! The final sentence can also specify the two least cardinals
directly. Families are sets of subsets and the union is the internal
set-theoretic union of the whole family. -/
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

section
variable (M : Structure.{u})

set_predicate BadFamily_d / badFamily_m (N F) in M :=
  ⟪F ⊆ N ∧ ∃ X, Formula.satisfies_isUnion_iff(X,F) ∧ X ∉ N⟫

set_predicate MeasureIdeals_d / measureIdeals_m (w P C E D L A z o d t N K) in M :=
  ⟪(∀ X, X ∈ N ↔ Outer_d(w,P,C,E,D,d,t,X)) ∧
    (∀ X, X ∈ K ↔ AllLaws_d(w,P,C,E,D,L,A,z,o,d,X))⟫

end

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate BadSize_d / badSize_m (N a) in M using J :=
  ⟪∃ F, Formula.satisfies_cardinalLessOrEqual_iff(F,a) ∧ BadFamily_d(N,F)⟫

set_predicate LeastBad_d / leastBad_m (N a) in M using J :=
  ⟪Formula.satisfies_isCardinal_iff(a) ∧ BadSize_d(N,a) ∧
    ∀ i ∈ a, ∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,i) → ¬ BadFamily_d(N,F)⟫

set_predicate CardinalGap_d / cardinalGap_m () bound in M using J :=
  ⟪∃ w P C E D L A z o d t N K a b,
    Windows_d(w,P,C,E) ∧ Scale_d(w,D,L,A,z,o,d) ∧
    Probability_d(w,P,C,D,L,A,z,o,d,t) ∧ FairTest_d(w,C,D,d,t) ∧
    MeasureIdeals_d(w,P,C,E,D,L,A,z,o,d,t,N,K) ∧
    LeastBad_d(N,a) ∧ LeastBad_d(K,b) ∧ a ∈ b⟫

end

def cardinalGap : Sentence := ⟨cardinalGap_m,cardinalGap_m_freeClosed⟩

theoremₛ least_bad_exists (h : BadFamily_d M N F) : ∃ a, LeastBad_d pairs N a := by
  obtain_dep ⟨c,hc⟩ := ZFC.cardinal_rep_l pairs Z F
  obtain_dep ⟨j,hj⟩ := hc.2.symm zf pairs
  let ρ := (Definable.nilEnv N).push N
  let φ : UnarySchema 1 := {code := closedₛ badSize_m (.bound 1) .newest}
  have read i : φ.denote ρ i ↔ BadSize_d pairs N i :=
    readₛ badSize_sat_l pairs Z.1 (ρ.push i) (.bound 1) .newest
  exact Characteristics.least_size Z (W := BadFamily_d M N) φ ρ read hc.1.1
    ⟨F,⟨j,hj.1⟩,h⟩

theoremₛ least_bad_bound (a₀ : LeastBad_d pairs N a)
    (size : card F I) (h : BadFamily_d M N F) : card a I := by
  obtain_dep ⟨c,hc⟩ := ZFC.cardinal_rep_l pairs Z I
  obtain_dep ⟨j,hj⟩ := hc.2.symm zf pairs
  obtain_dep ⟨r,hr⟩ := hc.2
  have g : M.MemberSubset a c := by
    rcases KP.ordinal_trichotomy_l kp a₀.1.1 hc.1.1 with e|lt|gt
    · exact e ▸ fun _ k => k
    · exact hc.1.1.transitive.memberSubset lt
    exact (a₀.2.2 c gt F (CantorMass.trans Z size ⟨j,hj.1⟩) h).elim
  exact CantorMass.trans Z (CantorMass.inc Z g) ⟨r,hr.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
