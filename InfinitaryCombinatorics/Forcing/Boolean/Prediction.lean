import InfinitaryCombinatorics.Forcing.Boolean.PredictionRead

/-! Baire prediction and evasion. The code for a predictor contains
both its own infinite set of stages and its entire table. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

def predictsEvent (x p : Name B) :=
  value ((args x p).push naturals) (predicts_m (.bound 0) (.bound 1) (.bound 2))

theorem predicts_reads (x p : Name B) :
    Reads (predictsEvent x p)
      (fun V => Predicts_d V.pairs (V.proj naturals) (V.proj x) (V.proj p)) := by
  intro V
  unfold predictsEvent
  rw [← V.truth,predicts_sat_l V.pairs V.extensional]
  rfl

theorem predicts_eq (v : ℕ → ℕ → B) (p : PredictorCode B) (hp : PredictorName p) :
    predictsEvent (graph v) (predictor p) = predictsValue v p := by
  let x := graph v
  let d := real p.1
  let t := table p.2
  have missed := read_often (p := missEvent x d t)
    (R := fun V => Miss_d V.pairs (V.proj naturals) (V.proj x) (V.proj d) (V.proj t))
    (miss_reads x d t)
  have eq (V : Point B) : V.holds (predictsEvent x (predictor p)) ↔
      V.holds (infiniteValue (fun n => missEvent x d t (num n)))ᶜ := by
    rw [predicts_reads,V.compl,missed]
    constructor
    · rintro ⟨a,b,code,hit⟩
      obtain ⟨rfl,rfl⟩ := V.pairs.injective code (V.ordered_code d t)
      exact hit
    · exact fun h => ⟨_,_,V.ordered_code d t,h⟩
  have e := le_antisymm (le_of_points fun V => (eq V).mp) (le_of_points fun V => (eq V).mpr)
  change predictsEvent x (predictor p) = _
  rw [e]
  simp only [x,d,t,infiniteValue,miss_eq,bits_real,rows_graph,entry_table hp.2,
    compl_iInf,compl_iSup,predictsValue]

def predictionCode : RelationCode (baireCode (B := B)) predictorCode predictsValue where
  rel V := Predicts_d V.pairs (V.proj naturals)
  event := predictsEvent
  read := predicts_reads
  eval x p _ hp := predicts_eq x p hp

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)
set_predicate BelowEvasion_d / belowEvasion_m (w W μ) in M using I :=
  ⟪∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,μ) →
    (∀ x ∈ A, Formula.satisfies_isFunctionFromTo_iff(x,w,w)) →
    ∃ p, predictor_sat_l(w,W,p) ∧ ∀ x ∈ A, ¬ ¬ predicts_sat_l(w,x,p)⟫

set_predicate EvasionAt_d / evasionAt_m (w W κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,κ) ∧
      (∀ x ∈ A, Formula.satisfies_isFunctionFromTo_iff(x,w,w)) ∧
      ∀ p, predictor_sat_l(w,W,p) → ∃ x ∈ A, ¬ predicts_sat_l(w,x,p)) ∧
    ∀ μ ∈ κ, belowEvasion_sat_l(w,W,μ)⟫

set_predicate BelowPrediction_d / belowPrediction_m (w W μ) in M using I :=
  ⟪∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,μ) →
    (∀ p ∈ A, predictor_sat_l(w,W,p)) →
    ∃ x, Formula.satisfies_isFunctionFromTo_iff(x,w,w) ∧ ∀ p ∈ A, ¬ predicts_sat_l(w,x,p)⟫

set_predicate PredictionAt_d / predictionAt_m (w W κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,κ) ∧
      (∀ p ∈ A, predictor_sat_l(w,W,p)) ∧
      ∀ x, Formula.satisfies_isFunctionFromTo_iff(x,w,w) → ∃ p ∈ A, predicts_sat_l(w,x,p)) ∧
    ∀ μ ∈ κ, belowPrediction_sat_l(w,W,μ)⟫
end

theorem Point.prediction_at (U : Point B) {κ μ : Cardinal}
    (b : BoundingValue PartitionName PredictorName (predictsValue (B := B)) κ)
    (d : DominatingValue PartitionName PredictorName (predictsValue (B := B)) μ) :
    EvasionAt_d U.pairs (U.proj naturals) (U.proj words) (U.proj (ordName κ.ord)) ∧
    PredictionAt_d U.pairs (U.proj naturals) (U.proj words) (U.proj (ordName μ.ord)) := by
  constructor
  · apply predictionCode.bounding U b (p := fun a =>
      value ((args words a).push naturals) (belowEvasion_m (.bound 0) (.bound 1) (.bound 2)))
    intro a V
    rw [← V.truth,belowEvasion_sat_l V.pairs V.extensional]
    rfl
  · apply predictionCode.minimum U d (p := fun a =>
      value ((args words a).push naturals) (belowPrediction_m (.bound 0) (.bound 1) (.bound 2)))
    intro a V
    rw [← V.truth,belowPrediction_sat_l V.pairs V.extensional]
    rfl

end InfinitaryCombinatorics.Forcing.Boolean
