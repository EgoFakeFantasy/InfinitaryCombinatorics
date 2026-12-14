import InfinitaryCombinatorics.Forcing.RandomSupport

/-! Pairwise distinct random reals. The diagonal has null sections
by atomlessness. The bit comparison below has Boolean value one for
each distinct pair, simultaneously for the whole ground index set. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon
open scoped ENNReal

variable {I : Type}

noncomputable def real (i : I) (n : ℕ) : Algebra I :=
  value (prob I) {x | x i n = true}

theorem diagonal_null {i j : I} (ne : i ≠ j) : prob I {x | x i = x j} = 0 := by
  have ind : iIndepFun (fun i : I => fun x : Sample I => x i) (prob I) :=
    iIndepFun_infinitePi (P := fun _ : I => law) (X := fun _ => id) (fun _ => measurable_id)
  have mp (k : I) : Measurable (fun x : Sample I => x k) := measurable_pi_apply k
  have row (k : I) : (prob I).map (fun x => x k) = law :=
    Measure.infinitePi_map_eval (fun _ => law) k
  have meas : MeasurableSet (Set.diagonal (ℕ → Bool)) := measurableSet_diagonal
  change prob I ((fun x : Sample I => (x i,x j)) ⁻¹' Set.diagonal (ℕ → Bool)) = 0
  rw [← Measure.map_apply ((mp i).prodMk (mp j)) meas,
    (ind.indepFun ne).map_prod_eq_prod_map_map (mp i).aemeasurable (mp j).aemeasurable,
    row i,row j]
  refine Measure.measure_prod_null_of_ae_null meas (Filter.Eventually.of_forall fun x => ?_)
  change law {y | x = y} = 0
  exact measure_mono_null (fun _ h => Eq.symm h) (null_admissible.2 x)

theorem distinct {i j : I} (ne : i ≠ j) :
    (⨆ n, (real i n ⊓ (real j n)ᶜ) ⊔ (real j n ⊓ (real i n)ᶜ)) = ⊤ := by
  let D (n : ℕ) (b : Bool) := {x : Sample I | x i n = b ∧ x j n ≠ b}
  have meas (s : I) (n : ℕ) (b : Bool) : MeasurableSet {x : Sample I | x s n = b} := by
    have m : Measurable (fun x : Sample I => x s n) := by fun_prop
    exact m (measurableSet_singleton b)
  have m (n b) : MeasurableSet (D n b) := (meas i n b).inter (meas j n b).compl
  have total : value (prob I) (⋃ n, ⋃ b, D n b) = ⊤ := by
    have h := MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (m n))
    apply compl_eq_bot.mp
    rw [← value_compl h,value_bot h.compl]
    refine measure_mono_null ?_ (diagonal_null ne)
    exact fun x hx => funext fun n => Classical.byContradiction fun e =>
      hx (mem_iUnion₂.mpr ⟨n,x i n,rfl,Ne.symm e⟩)
  rw [value_union (fun n => MeasurableSet.iUnion (m n))] at total
  refine top_unique (total.ge.trans (iSup_le fun n => le_iSup_of_le n ?_))
  rw [value_union (m n)]
  refine iSup_le fun b => ?_
  unfold real
  rw [← value_compl (meas j n true),← value_compl (meas i n true)]
  cases b
  · refine le_sup_of_le_right (le_inf (value_mono ?_) (value_mono ?_))
    · exact fun _ h => Bool.eq_true_of_not_eq_false h.2
    exact fun _ h => Bool.eq_false_iff.mp h.1
  exact le_sup_of_le_left (le_inf (value_mono fun _ h => h.1) (value_mono fun _ h => h.2))

end Random.Product

end InfinitaryCombinatorics.Forcing
