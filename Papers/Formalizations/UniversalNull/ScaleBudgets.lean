import Formalizations.UniversalNull.ScaleRecover

/-! The successive halves in every candidate scale have the intended
precision, including the initial half rather than the full unit. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

variable {U : StandardWorld.{u}}

variable (r : Ruler U)

theorem Ruler.half_some (n : ℕ) :
    ∃ q, EdgeRel_d U.model r.d (U.nat n) (r.num q) := by
  obtain ⟨x,h,k⟩ := r.half.1 _ (U.check_mem n)
  obtain ⟨q,rfl⟩ := r.num_all h
  exact ⟨q,(k _ h).mpr fun _ => Iff.rfl⟩

theorem Ruler.half_at (n : ℕ) (q : ℚ)
    (h : EdgeRel_d U.model r.d (U.nat n) (r.num q)) : precision n = q := by
  induction n generalizing q with
  | zero =>
    have t := r.half.2.1 _ (U.check_mem 0) _ (r.num_mem q) U.empty_check h
    rw [← r.num_one,r.num_sum] at t
    have d : precision 0 + precision 0 = 1 := by norm_num [precision]
    exact (mul_left_cancel₀ (show (2 : ℚ) ≠ 0 by norm_num)
      (by rw [two_mul,two_mul,d,t]))
  | succ n ih =>
    obtain ⟨p,k⟩ := r.half_some n
    have t := r.half.2.2 _ (U.check_mem n) _ (U.check_mem (n+1)) _ (r.num_mem p) _
      (r.num_mem q) ((U.next_iff n _).mpr rfl) k h
    rw [r.num_sum] at t
    exact (mul_left_cancel₀ (show (2 : ℚ) ≠ 0 by norm_num)
      (by rw [two_mul,two_mul,precision_double,t,ih p k]))

theorem Ruler.half_exact (n : ℕ) :
    EdgeRel_d U.model r.d (U.nat n) (r.num (precision n)) := by
  obtain ⟨q,h⟩ := r.half_some n
  rwa [r.half_at n q h]

theorem Ruler.budget_iff (t W : U.model.Domain) (n : ℕ) :
    BudgetTest_d U.model r.D r.d t (U.nat n) W ↔
      EdgeRel_d U.model t W (r.num (precision n)) := by
  refine ⟨?_,fun k => ⟨_,r.num_mem _,r.half_exact n,k⟩⟩
  rintro ⟨x,h,e,b⟩
  obtain ⟨q,rfl⟩ := r.num_all h
  rwa [r.half_at n q e]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
