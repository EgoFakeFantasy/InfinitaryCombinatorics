import Formalizations.UniversalNull.FiniteCoordinates

/-! The closed upper rationals of a real number in the unit interval.
Two disjoint-sum inequalities on these cuts force exact additivity. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace
variable {M : Type u} [CompleteBooleanAlgebra M] {μ : Measure Bits}

def ClosedUnitCut (P : ℚ → Prop) : Prop :=
  (∀ q, P q → 0 ≤ q) ∧ (∀ q, 1 ≤ q → P q) ∧
    ∀ q, P q ↔ ∀ r, q < r → P r

theorem closed_unit_real {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) :
    ClosedUnitCut (fun q => x ≤ (q : ℝ)) := by
  refine ⟨fun q h => ?_,fun q h => ?_,fun q => ⟨fun h r l => h.trans ?_,fun h => ?_⟩⟩
  · exact_mod_cast a.trans h
  · exact b.trans (by exact_mod_cast h)
  · exact_mod_cast l.le
  by_contra! l
  obtain ⟨r,g,f⟩ := exists_rat_btwn l
  exact f.not_ge (h r (by exact_mod_cast g))

theorem ClosedUnitCut.real {P : ℚ → Prop} (h : ClosedUnitCut P) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ ∀ q, P q ↔ x ≤ (q : ℝ) := by
  let S : Set ℝ := (fun q : ℚ => (q : ℝ)) '' {q | P q}
  have l : (0 : ℝ) ∈ lowerBounds S := by
    rintro _ ⟨q,hq,rfl⟩
    change (0 : ℝ) ≤ (q : ℝ)
    exact_mod_cast h.1 q hq
  have o : (1 : ℝ) ∈ S := ⟨1,h.2.1 _ le_rfl,by simp⟩
  have d : BddBelow S := ⟨0,l⟩
  have e : S.Nonempty := ⟨_,o⟩
  refine ⟨sInf S,le_csInf e l,csInf_le d o,fun q =>
    ⟨fun a => csInf_le d ⟨q,a,rfl⟩,fun a => (h.2.2 q).mpr ?_⟩⟩
  intro r hqr
  obtain ⟨_,⟨t,ht,rfl⟩,b⟩ := exists_lt_of_csInf_lt e
    (a.trans_lt (show (q : ℝ) < (r : ℝ) by exact_mod_cast hqr))
  change (t : ℝ) < (r : ℝ) at b
  exact (h.2.2 t).mp ht r (by exact_mod_cast b)

theorem cut_sum {x y z : ℝ}
    (lo : ∀ q r : ℚ, x ≤ q → y ≤ r → z ≤ (q : ℝ) + r)
    (hi : ∀ q r : ℚ, (q : ℝ) < x → (r : ℝ) < y → (q : ℝ) + r < z) :
    z = x + y := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨q,a,b⟩ := exists_rat_btwn (show x < z - y by linarith)
    obtain ⟨r,c,d⟩ := exists_rat_btwn (show y < z - (q : ℝ) by linarith)
    linarith [lo q r a.le c.le]
  by_contra! h
  obtain ⟨q,a,b⟩ := exists_rat_btwn (show z - y < x by linarith)
  obtain ⟨r,c,d⟩ := exists_rat_btwn (show z - (q : ℝ) < y by linarith)
  linarith [hi q r b d]

def precision (j : ℕ) : ℚ := (2⁻¹ : ℚ) ^ (j+1)

theorem precision_budget (j : ℕ) :
    (precision j : ℝ) = (budget j).toReal := by
  simp [precision,budget]

theorem precision_iff {x : ℝ≥0∞} (h : x ≠ ∞) (j : ℕ) :
    x.toReal ≤ (precision j : ℝ) ↔ x ≤ budget j := by
  rw [precision_budget,ENNReal.toReal_le_toReal h]
  simp [budget]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
