import InfinitaryCombinatorics.InnerModel.Guessing.Meeting
import YesMetaZFC.SetTheory.Ord.Arithmetic.Semantics

/-! # The local guessing principle in the object language

The indices, tables, functions and cardinal bounds are internal sets.
A test of infinite initial order type has no greatest element, so saying
that it is contained in γ and accumulates there expresses that γ is
its supremum. The accumulation witness comes from a strictly earlier row.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal

set_predicate NoLast / noLast_m (T) in M :=
  ⟪∀ x ∈ T, ∃ y ∈ T, x ∈ y⟫

set_predicate Next / next_m (E i j) in M :=
  ⟪((∀ x, ¬ x ∈ i) ∨ i ∈ E) ∧ j ∈ E ∧ i ∈ j ∧
    ∀ x ∈ E, i ∈ x → ¬ x ∈ j⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Multiple / multiple_m (w j) in M using I :=
  ⟪∃ ρ ξ, Formula.satisfies_isInfiniteCardinal_iff(w,ρ) ∧
    Formula.satisfies_equinumerous_iff(j,ρ) ∧ Formula.satisfies_isOrdinal_iff(ξ) ∧
    Formula.satisfies_isOrdinalMultiplication_iff(j,ρ,ξ)⟫

set_predicate Below / below_m (X μ) in M using I :=
  ⟪∃ a ∈ μ, Formula.satisfies_cardinalLessOrEqual_iff(X,a)⟫

set_predicate OfType / ofType_m (X κ) in M using I :=
  ⟪∃ r, Or_subset_rank_d(X,κ,r)⟫

set_predicate Table / table_m (w j T) in M using I :=
  ⟪T ⊆ j ∧ Formula.satisfies_equinumerous_iff(T,w) ∧ NoLast(T)⟫

set_predicate Rows / rows_m (w μ E P) in M using I :=
  ⟪(∃ R, Formula.satisfies_isFunctionFromTo_iff(P,E,R)) ∧
    (∀ j Q, Formula.satisfies_orderedPairMem_iff(j,Q,P) →
      Below(Q,μ) ∧ ∀ T ∈ Q, Table(w,j,T)) ∧
    ∀ i j R Q, Formula.satisfies_orderedPairMem_iff(i,R,P) →
      Formula.satisfies_orderedPairMem_iff(j,Q,P) → i ∈ j → R ⊆ Q⟫

set_predicate Early / early_m (w μ κ E P) in M using I :=
  ⟪∀ X, X ⊆ μ → OfType(X,κ) → ∀ γ ∈ μ,
    X ⊆ γ → Oc_acc_d(X,γ) → Oc_acc_d(E,γ) →
    ∃ j ∈ γ, Oc_acc_d(E,j) ∧
      (∃ U, (∀ x, x ∈ U ↔ x ∈ X ∧ x ∈ j) ∧ Below(U,κ)) ∧
      ∃ Q, Formula.satisfies_orderedPairMem_iff(j,Q,P) ∧ ∃ T ∈ Q, Hit(w,T,X)⟫

set_predicate Intervals / intervals_m (w κ E P) in M using I :=
  ⟪∀ i j, Next(E,i,j) → ∀ X, X ⊆ j → (∀ x ∈ X, ¬ x ∈ i) → OfType(X,κ) →
    ∃ Q, Formula.satisfies_orderedPairMem_iff(j,Q,P) ∧
      ∃ T ∈ Q, T ⊆ j ∧ (∀ x ∈ T, i ∈ x) ∧ Hit(w,T,X)⟫

set_predicate Witness / witness_m (w μ κ E P) in M using I :=
  ⟪Oc_club_d(μ,E) ∧ (∀ j ∈ E, Multiple(w,j)) ∧ Rows(w,μ,E,P) ∧
    Early(w,μ,κ,E,P) ∧ Intervals(w,κ,E,P)⟫

set_predicate LocalPr / localPr_m (w μ κ) in M using I :=
  ⟪Formula.satisfies_isInfiniteCardinal_iff(w,κ) ∧
    Formula.satisfies_isCardinal_iff(μ) ∧ κ ∈ μ ∧ ∃ E P, Witness(w,μ,κ,E,P)⟫

/-- Only meeting families in the indicated cardinal interval are needed. -/
set_predicate MeetingRange / meetingRange_m (w θ μ) in M using I :=
  ⟪∀ ρ ∈ μ, Formula.satisfies_isCardinal_iff(ρ) → θ ⊆ ρ → HasMeeting(w,θ,ρ)⟫

set_predicate GlobalLaw / globalLaw_m () in M using I :=
  ⟪∀ w θ κ μ d, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isInfiniteCardinal_iff(w,θ) →
    Formula.satisfies_isCardinal_iff(κ) → Formula.satisfies_isCardinal_iff(μ) →
    θ ∈ κ → κ ∈ μ → Formula.satisfies_isCofinality_iff(d,κ) → w ∈ d →
    MeetingRange(w,θ,μ) → LocalPr(w,μ,κ)⟫

set_predicate AboveOmegaOne / aboveOmegaOne_m () in M using I :=
  ⟪∀ w θ κ μ d, Formula.satisfies_isOmega_iff(w) → hartogs_sat_l(θ,w) →
    Formula.satisfies_isCardinal_iff(κ) → Formula.satisfies_isCardinal_iff(μ) →
    θ ∈ κ → κ ∈ μ → Formula.satisfies_isCofinality_iff(d,κ) → w ∈ d →
    LocalPr(w,μ,κ)⟫

end

def globalPrinciple : Sentence := ⟨globalLaw_m,globalLaw_m_freeClosed⟩
def aboveOmegaOne : Sentence := ⟨aboveOmegaOne_m,aboveOmegaOne_m_freeClosed⟩

theoremₛ global_iff (Z : M.Models ZF) :
    M.SatisfiesSentence globalPrinciple ↔ GlobalLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed globalPrinciple f).symm.trans
    (globalLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ above_iff (Z : M.Models ZF) :
    M.SatisfiesSentence aboveOmegaOne ↔ AboveOmegaOne (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed aboveOmegaOne f).symm.trans
    (aboveOmegaOne_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

end InfinitaryCombinatorics.DoddJensen.Guessing
