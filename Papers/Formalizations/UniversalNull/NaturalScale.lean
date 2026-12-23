import Formalizations.UniversalNull.ModelProbabilities

/-! Decode rational comparisons without relying on a particular copy
of the rationals. The natural triple (n,m,k), for positive n, determines
the unique price p satisfying n*p + m = k. -/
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

section
variable (M : Structure.{u})
set_predicate Ratio_d / ratio_m (w D A z o x n m k) in M :=
  ⟪∃ u ∈ D, ∃ v ∈ D, ∃ t ∈ D,
    Repeated_d(w,D,A,z,n,x,u) ∧ Repeated_d(w,D,A,z,m,o,v) ∧
    Repeated_d(w,D,A,z,k,o,t) ∧ TernaryRel_d(A,u,v,t)⟫
end

variable {U : StandardWorld.{u}} (r : Ruler U)

theorem Ruler.repeated_at (n : ℕ) (x : r.Entry) :
    Repeated_d U.model U.w r.D r.A r.z (U.nat n) x.val (n • x).val := by
  intro R h k
  induction n with
  | zero =>
    rw [zero_smul]
    exact h _ (U.check_mem 0) U.empty_check
  | succ n ih =>
    rw [succ_nsmul]
    exact k _ (U.check_mem _) _ (U.check_mem _) _ (n • x).mem _ (n • x + x).mem
      ((U.next_iff n _).mpr rfl) ih (r.add_spec _ _)

theorem Ruler.rat_mul_nat (n : ℕ) (q : ℚ) : r.rat (n * q) = n • r.rat q := by
  induction n with
  | zero => simp [r.rat_zero]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,r.rat_add,ih,succ_nsmul]

theorem Ruler.rat_nat (n : ℕ) : r.rat n = n • r.unit := by
  simpa only [mul_one,r.rat_one] using r.rat_mul_nat n 1

theorem Ruler.ratio_iff (q : ℚ) (n m k : ℕ) :
    Ratio_d U.model U.w r.D r.A r.z r.o (r.num q) (U.nat n) (U.nat m) (U.nat k) ↔
      (n : ℚ) * q + m = k := by
  rw [← r.rat_injective.eq_iff,r.rat_add,r.rat_mul_nat,r.rat_nat,r.rat_nat]
  constructor
  · rintro ⟨u,hu,v,hv,t,ht,a,b,c,e⟩
    have l := (r.sum_value ⟨u,hu⟩ ⟨v,hv⟩ ⟨t,ht⟩).mp e
    rw [r.repeated_value n (r.rat q) ⟨u,hu⟩ a,r.repeated_value m r.unit ⟨v,hv⟩ b,
      r.repeated_value k r.unit ⟨t,ht⟩ c] at l
    exact l.symm
  intro e
  exact ⟨_,(n • r.rat q).mem,_,(m • r.unit).mem,_,(k • r.unit).mem,
    r.repeated_at n (r.rat q),r.repeated_at m r.unit,r.repeated_at k r.unit,
    (r.sum_value (n • r.rat q) (m • r.unit) (k • r.unit)).mpr e.symm⟩

include r in
theorem Ruler.ratio_exists (q : ℚ) :
    ∃ n m k : ℕ, 0 < n ∧ (n : ℚ) * q + m = k := by
  obtain ⟨n,hn,non,m,hm,k,hk,g⟩ := r.fractions (r.num q) (r.num_mem q)
  obtain ⟨n,rfl⟩ := U.ordinary_nat hn
  obtain ⟨m,rfl⟩ := U.ordinary_nat hm
  obtain ⟨k,rfl⟩ := U.ordinary_nat hk
  exact ⟨n,m,k,Nat.pos_of_ne_zero (by rintro rfl; exact U.empty_check _ non.choose_spec),
    (r.ratio_iff q n m k).mp g⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
