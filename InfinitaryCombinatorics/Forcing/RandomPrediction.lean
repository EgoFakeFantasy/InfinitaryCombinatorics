import InfinitaryCombinatorics.Forcing.PredictorValues
import InfinitaryCombinatorics.Forcing.RandomCounting
import InfinitaryCombinatorics.Forcing.RandomPredictionEvent
import InfinitaryCombinatorics.Forcing.RandomReadReal
import InfinitaryCombinatorics.Invariants.PredictionNull

/-! Translate all finite tests to measurable events, then apply
independence outside the countable support of the entire predictor. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon Filter
open scoped ENNReal

variable {I : Type}

variable {code : Bits → ℕ → ℕ}

theorem predicts_null {p : PredictorCode (Algebra I)}
    (m : Measurable code) (small : ∀ p, nullIdeal.Small (· ∈ {x | Predicts (code x) p}))
    (hp : PredictorName p) :
    {i | predictsValue (realName i code) p ≠ ⊥}.Countable := by
  obtain ⟨e,f,mf,active,answer,coh,S,c,ind⟩ := read_predictor hp
  apply c.mono
  intro i hi
  by_contra out
  apply hi
  let g (x : Sample I) := (f x,x i)
  have mg : Measurable g := mf.prodMk (measurable_pi_apply i)
  have first (t : Query) : MeasurableSet {x | f x (e t) = true} :=
    ((measurable_pi_apply _).comp mf) (measurableSet_singleton true)
  have second (j a : ℕ) : MeasurableSet {x : Sample I | code (x i) j = a} :=
    (((measurable_pi_apply j).comp m).comp (measurable_pi_apply i)) (measurableSet_singleton a)
  let W (n : ℕ) (s : Fin n → ℕ) (a : ℕ) := g ⁻¹' wrong code e n s a
  have wm (n s a) : MeasurableSet (W n s a) := by
    simp only [W,wrong,preimage_inter,preimage_iInter,preimage_compl]
    exact (((first (.inl n)).inter (MeasurableSet.iInter fun j : Fin n => second j (s j))).inter
      (second n a)).inter (first (.inr ⟨n,s,a⟩)).compl
  have eq (n s a) : value (prob I) (W n s a) =
      p.1 n ⊓ prefixValue (realName i code) s ⊓ realName i code n a ⊓ (p.2 n s a)ᶜ := by
    let H (j : Fin n) := second j (s j)
    have ma := first (.inl n)
    have mb := first (.inr ⟨n,s,a⟩)
    simp only [W,wrong,preimage_inter,preimage_iInter,preimage_compl]
    refine (value_inter (((ma.inter (MeasurableSet.iInter H)).inter (second n a))) mb.compl).trans
      (congrArg₂ (· ⊓ ·) ?_ ((value_compl mb).trans (congrArg (fun z : Algebra I => zᶜ) (answer n s a))))
    refine (value_inter (ma.inter (MeasurableSet.iInter H)) (second n a)).trans
      (congrArg₂ (· ⊓ ·) ?_ rfl)
    exact (value_inter ma (MeasurableSet.iInter H)).trans
      (congrArg₂ (· ⊓ ·) (active n) (value_iInter H))
  refine iSup_eq_bot.mpr fun k => ?_
  have z : value (prob I) (g ⁻¹' successTail code e k) = ⊥ := by
    apply (value_bot (mg (successTail_meas m e k))).mpr
    exact independent_null mf (ind i out) (successTail_meas m e k)
      (coh.mono fun _ h => successTail_null small h k)
  refine bot_unique (le_trans ?_ z.le)
  simp only [successTail,preimage_iInter,preimage_compl]
  have meas (n : ℕ) (s : Fin n → ℕ) := MeasurableSet.iInter fun a => (wm n s a).compl
  have outer (n : Set.Ici k) := MeasurableSet.iInter (meas n.val)
  refine le_trans ?_ (value_iInter (μ := prob I) outer).ge
  refine le_iInf fun n => le_trans ?_ (value_iInter (μ := prob I) (meas n.val)).ge
  refine le_iInf fun s => le_trans ?_ (value_iInter (μ := prob I) (fun a => (wm n.val s a).compl)).ge
  refine le_iInf fun a => ((iInf_le _ n.val).trans ((iInf_le _ n.property).trans
    ((iInf_le _ s).trans (iInf_le _ a)))).trans ?_
  exact ((value_compl (μ := prob I) (wm n.val s a)).trans
    (congrArg (fun z : Algebra I => zᶜ) (eq n.val s a))).ge

theorem prediction_values (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue PartitionName PredictorName (predictsValue (B := Algebra I)) ℵ₁ ∧
    DominatingValue PartitionName PredictorName (predictsValue (B := Algebra I)) #I := by
  obtain ⟨code,m,small⟩ := Prediction.measurable_code
  exact Predictors.values (fun i => realName i code) (fun i => realName_valid i m)
    (fun _ => predicts_null m small) big ((mk_set_le _).trans (count_sequences
      (count_sequences (size (aleph0_lt_aleph_one.le.trans big) pow) pow) pow))

end Random.Product


end InfinitaryCombinatorics.Forcing
