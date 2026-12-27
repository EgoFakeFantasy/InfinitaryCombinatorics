import Formalizations.MeetingMADNamed.NamedEDFin
import InfinitaryCombinatorics.Filters.Summable

/-! Additive fragmented ideals on an actual tagged finite-row carrier. -/
namespace Formalizations.MeetingMADAdditive
open Set Cardinal Finset
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal PcfProject.Ideal
open Formalizations.MeetingMAD
open scoped NNReal ENNReal

abbrev RowSystem := ℕ → Finset ℕ
abbrev Point (C : RowSystem) := Tagged (fun n => (↑(C n) : Set ℕ))
abbrev Row (C : RowSystem) (n : ℕ) := {x : ℕ // x ∈ C n}

def tag {C : RowSystem} {n : ℕ} (x : Row C n) : Point C :=
  ⟨(n,x.val),x.property⟩

theorem tag_injective (C : RowSystem) (n : ℕ) :
    Function.Injective (tag : Row C n → Point C) := by
  intro x y h
  exact Subtype.ext (congrArg (fun p : Point C => p.val.2) h)

/-- The finite trace of the actual set, as a finite set of row vertices. -/
noncomputable def rowPart (C : RowSystem) (X : Set (Point C)) (n : ℕ) : Finset (Row C n) := by
  classical
  exact (C n).attach.filter (fun x => tag x ∈ X)

@[simp] theorem mem_rowPart {C : RowSystem} {X : Set (Point C)} {n : ℕ} {x : Row C n} :
    x ∈ rowPart C X n ↔ tag x ∈ X := by
  classical
  simp [rowPart]

theorem rowPart_mono {C : RowSystem} {X Y : Set (Point C)} (h : X ⊆ Y) (n : ℕ) :
    rowPart C X n ⊆ rowPart C Y n :=
  fun _ hx => mem_rowPart.mpr (h (mem_rowPart.mp hx))

noncomputable def rowMass (C : RowSystem) (w : Point C → ℝ≥0)
    (X : Set (Point C)) (n : ℕ) : ℝ≥0 := by
  classical
  exact ∑ x ∈ (C n).attach, if tag x ∈ X then w (tag x) else 0

theorem rowMass_eq_part (C : RowSystem) (w : Point C → ℝ≥0) (X : Set (Point C)) (n : ℕ) :
    rowMass C w X n = ∑ x ∈ rowPart C X n, w (tag x) := by
  classical
  rw [rowMass,rowPart,Finset.sum_filter]

theorem rowMass_empty (C : RowSystem) (w : Point C → ℝ≥0) (n : ℕ) :
    rowMass C w ∅ n = 0 := by
  classical
  simp [rowMass]

theorem rowMass_mono {C : RowSystem} (w : Point C → ℝ≥0)
    {X Y : Set (Point C)} (h : X ⊆ Y) (n : ℕ) :
    rowMass C w X n ≤ rowMass C w Y n := by
  classical
  unfold rowMass
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : tag x ∈ X
  · simp [hx,h hx]
  · simp [hx]

theorem rowMass_union (C : RowSystem) (w : Point C → ℝ≥0)
    (X Y : Set (Point C)) (n : ℕ) :
    rowMass C w (X ∪ Y) n ≤ rowMass C w X n + rowMass C w Y n := by
  classical
  unfold rowMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : tag x ∈ X <;> by_cases hy : tag x ∈ Y <;> simp [hx,hy]

theorem rowMass_upper {C : RowSystem} {w : Point C → ℝ≥0}
    {X : Set (Point C)} {M : ℝ≥0} (hw : ∀ p ∈ X, w p ≤ M) (n : ℕ) :
    rowMass C w X n ≤ (rowPart C X n).card * M := by
  classical
  rw [rowMass_eq_part]
  calc
    _ ≤ ∑ x ∈ rowPart C X n, M :=
      Finset.sum_le_sum (fun x hx => hw _ (mem_rowPart.mp hx))
    _ = _ := by simp [nsmul_eq_mul]

theorem rowMass_lower {C : RowSystem} {w : Point C → ℝ≥0}
    {X : Set (Point C)} {ε : ℝ≥0} (hw : ∀ p ∈ X, ε ≤ w p) (n : ℕ) :
    (rowPart C X n).card * ε ≤ rowMass C w X n := by
  classical
  rw [rowMass_eq_part]
  calc
    _ = ∑ x ∈ rowPart C X n, ε := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun x hx => hw _ (mem_rowPart.mp hx))

theorem point_weight_le_mass {C : RowSystem} {w : Point C → ℝ≥0}
    {X : Set (Point C)} {p : Point C} (hp : p ∈ X) :
    w p ≤ rowMass C w X p.val.1 := by
  classical
  let x : Row C p.val.1 := ⟨p.val.2,p.property⟩
  have eq : tag x = p := Subtype.ext rfl
  have hx : x ∈ rowPart C X p.val.1 := mem_rowPart.mpr (eq.symm ▸ hp)
  rw [rowMass_eq_part]
  calc
    w p = w (tag x) := congrArg w eq.symm
    _ ≤ _ := Finset.single_le_sum (f := fun y : Row C p.val.1 => w (tag y))
      (fun _ _ => by positivity) hx

/-- Exact uniform bounded block-mass ideal, with no hidden properness
or growth predicate in smallness. -/
def additiveIdeal (C : RowSystem) (w : Point C → ℝ≥0) : SetIdeal (Point C) where
  Small S := ∃ M : ℝ≥0, ∀ n, rowMass C w {p | S p} n ≤ M
  empty_small := ⟨0,fun n => (rowMass_empty C w n).le⟩
  subset_small := by
    rintro A B ⟨M,hM⟩ hsub
    exact ⟨M,fun n => (rowMass_mono w hsub n).trans (hM n)⟩
  union_small := by
    rintro X Y ⟨M,hM⟩ ⟨N,hN⟩
    refine ⟨M+N,fun n => ?_⟩
    exact (rowMass_union C w {p | X p} {p | Y p} n).trans (add_le_add (hM n) (hN n))

theorem additive_small_iff (C : RowSystem) (w : Point C → ℝ≥0)
    (X : Set (Point C)) :
    (additiveIdeal C w).Small (· ∈ X) ↔ ∃ M : ℝ≥0, ∀ n, rowMass C w X n ≤ M :=
  Iff.rfl

theorem additive_proper_iff_unbounded (C : RowSystem) (w : Point C → ℝ≥0) :
    (additiveIdeal C w).IsProper ↔ ∀ M : ℝ≥0, ∃ n, M < rowMass C w univ n := by
  change (¬ ∃ M : ℝ≥0, ∀ n, rowMass C w univ n ≤ M) ↔ _
  push Not
  rfl

def high (C : RowSystem) (w : Point C → ℝ≥0) (ε : ℝ≥0) : Set (Point C) :=
  {p | ε ≤ w p}

theorem small_point_weight_bound {C : RowSystem} {w : Point C → ℝ≥0}
    {X : Set (Point C)} (h : (additiveIdeal C w).Small (· ∈ X)) :
    ∃ M : ℝ≥0, ∀ p ∈ X, w p ≤ M := by
  obtain ⟨M,hM⟩ := h
  exact ⟨M,fun p hp => (point_weight_le_mass hp).trans (hM p.val.1)⟩

end Formalizations.MeetingMADAdditive