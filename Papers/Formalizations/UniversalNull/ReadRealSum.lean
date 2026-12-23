import Formalizations.UniversalNull.ReadUnitReal

/-! Exact compatibility of the internal sum relation with addition
in the real numbers. Both directions reuse the finite mesh bounds. -/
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

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

open Samples

namespace StandardWorld.unitCode

variable {V : StandardWorld.{u}} {a b c : V.model.Domain}

theorem sum (h : V.unitCode a) (g : V.unitCode b) (k : V.unitCode c) :
    RealSum_d V.pairing V.w a b c ↔ h.value + g.value = k.value := by
  constructor
  · intro s
    have q (n : ℕ) :
        (h.digit n : ℝ) + g.digit n ≤ k.digit n + (1+1 : ℝ) ∧
        (k.digit n : ℝ) ≤ h.digit n + g.digit n + (1+1 : ℝ) := by
      have e := Mesh.sum_error h g k s (n : V.grid)
      rw [h.digit_eq,g.digit_eq,k.digit_eq,Mesh.Near] at e
      have t : h.digit n + g.digit n ≤ k.digit n + (1+1) ∧
          k.digit n ≤ h.digit n + g.digit n + (1+1) := by
        exact ⟨by exact_mod_cast e.1,by exact_mod_cast e.2⟩
      exact ⟨by exact_mod_cast t.1,by exact_mod_cast t.2⟩
    apply le_antisymm
    · refine remove_mesh_error (c := 4) fun n => ?_
      rw [mul_add]
      linarith [(q n).1,(h.enclosure n).2,(g.enclosure n).2,(k.enclosure n).1]
    refine remove_mesh_error (c := 3) fun n => ?_
    rw [mul_add]
    linarith [(q n).2,(h.enclosure n).1,(g.enclosure n).1,(k.enclosure n).2]
  intro s
  apply Mesh.real_sum h g k (1+1)
  intro i
  obtain ⟨n,rfl⟩ := V.grid_all i
  rw [h.digit_eq,g.digit_eq,k.digit_eq,Mesh.Near]
  have e : n * h.value + n * g.value = n * k.value := by rw [← mul_add,s]
  have m : (h.digit n : ℝ) + g.digit n ≤ k.digit n + (1+1 : ℝ) := by
    linarith [(h.enclosure n).1,(g.enclosure n).1,(k.enclosure n).2]
  have l : (k.digit n : ℝ) ≤ h.digit n + g.digit n + (1+1 : ℝ) := by
    linarith [(h.enclosure n).2,(g.enclosure n).2,(k.enclosure n).1]
  have u : h.digit n + g.digit n ≤ k.digit n + (1+1) := by exact_mod_cast m
  have v : k.digit n ≤ h.digit n + g.digit n + (1+1) := by exact_mod_cast l
  exact ⟨by exact_mod_cast u,by exact_mod_cast v⟩

end StandardWorld.unitCode

theorem StandardWorld.floor_unit {V : StandardWorld.{u}} {a} {x : ℝ} (b : 0 ≤ x ∧ x ≤ 1)
    (f : V.model.IsSetFunctionFromTo V.pairing a V.w V.w)
    (l : ∀ n k : ℕ, Entry_d V.model (V.nat n) (V.nat k) a →
      (k : ℝ) ≤ n*x ∧ n*x < (k:ℝ)+1) : ∃ h : V.unitCode a, h.value = x := by
  have g : V.unitCode a := by
    apply Mesh.real_of_bounds V.zfc V.windows.1 f
    · intro i j
      obtain ⟨n,rfl⟩ := V.grid_all i
      obtain ⟨k,rfl⟩ := V.grid_all j
      rw [V.grid_val,V.grid_val]
      intro p
      have y : (k:ℝ) ≤ n := (l n k p).1.trans (mul_le_of_le_one_right (by positivity) b.2)
      have m : k ≤ n := by exact_mod_cast y
      exact_mod_cast m
    intro i j u v
    obtain ⟨n,rfl⟩ := V.grid_all i
    obtain ⟨k,rfl⟩ := V.grid_all j
    obtain ⟨m,rfl⟩ := V.grid_all u
    obtain ⟨d,rfl⟩ := V.grid_all v
    simp only [V.grid_val]
    intro p q
    have y : (k:ℝ) * m ≤ ((d:ℝ)+1) * n := by
      linarith [mul_le_mul_of_nonneg_right (l n k p).1 (Nat.cast_nonneg m),
        mul_le_mul_of_nonneg_right (l m d q).2.le (Nat.cast_nonneg n)]
    have z : k*m ≤ (d+1)*n := by exact_mod_cast y
    exact_mod_cast z
  exact ⟨g,g.value_eq fun n => ((l _ _ (g.entry n))).imp_right le_of_lt⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
