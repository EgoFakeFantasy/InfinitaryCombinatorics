import Formalizations.MeetingMADArithmetic.Cube
import Formalizations.MeetingMAD.Safe

namespace Formalizations.MeetingMADArithmetic

open Set
open scoped BigOperators
open Formalizations.MeetingMAD

/-- A bounded finite-domain rank. The domain cardinal cutoff is exact:
a positive-step cube contains its strictly increasing chain of partial sums. -/
noncomputable def cubeRank (D : Finset ℤ) (A : Set ℤ) : ℕ := by
  classical
  exact ((Finset.range (D.card+1)).filter (fun d => Cube d (A ∩ ↑D))).sup id

theorem cube_mono {d : ℕ} {A B : Set ℤ} (h : A ⊆ B) :
    Cube d A → Cube d B := by
  rintro ⟨b,u,hu,hc⟩
  exact ⟨b,u,hu,fun S => h (hc S)⟩

theorem cubeRank_mono (D : Finset ℤ) : Monotone (cubeRank D) := by
  classical
  intro A B hab
  unfold cubeRank
  apply Finset.sup_mono
  intro d hd
  obtain ⟨hr,hc⟩ := Finset.mem_filter.mp hd
  have hi : A ∩ (↑D : Set ℤ) ⊆ B ∩ (↑D : Set ℤ) := fun _ hx => ⟨hab hx.1,hx.2⟩
  exact Finset.mem_filter.mpr ⟨hr, cube_mono hi hc⟩

theorem cubeRank_le {D : Finset ℤ} {A : Set ℤ} {K : ℕ}
    (h : ∀ d, Cube d A → d ≤ K) : cubeRank D A ≤ K := by
  classical
  unfold cubeRank
  refine Finset.sup_le ?_
  intro d hd
  exact h d (cube_mono (Set.inter_subset_left) (Finset.mem_filter.mp hd).2)

theorem cubeRank_empty (D : Finset ℤ) : cubeRank D ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply cubeRank_le
  rintro d ⟨b,u,hu,hc⟩
  exact (hc ∅).elim

/-- Positive finite block cubes of arbitrary dimension fit the cardinal range. -/
theorem cube_dim_le_card {D : Finset ℤ} {d : ℕ}
    (h : Cube d (↑D : Set ℤ)) : d < D.card := by
  classical
  obtain ⟨b,u,hu,hc⟩ := h
  let P (k : Fin (d+1)) : Finset (Fin d) := Finset.univ.filter (fun i => i.val < k.val)
  let y (k : Fin (d+1)) := b + ∑ i ∈ P k, u i
  have hy (k : Fin (d+1)) : y k ∈ D := hc (P k)
  have hmono : StrictMono y := by
    intro i j hij
    have hsub : P i ⊆ P j := by
      intro t ht
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      omega
    have hi : i.val < d := by omega
    let t : Fin d := ⟨i.val,hi⟩
    have ht : t ∈ P j ∧ t ∉ P i := by simp [P,t]; exact hij
    have hs : P i ⊂ P j := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, by
      intro he
      exact ht.2 (he ▸ ht.1)⟩
    have hlt : (∑ t ∈ P i, u t) < ∑ t ∈ P j, u t := by
      exact Finset.sum_lt_sum_of_subset hsub ht.1 ht.2 (hu t) (fun j _ _ => le_of_lt (hu j))
    dsimp [y]
    omega
  let f : Fin (d+1) → D := fun k => ⟨y k,hy k⟩
  have hf : Function.Injective f := fun i j hij => hmono.injective (congrArg Subtype.val hij)
  have hh := Fintype.card_le_of_injective f hf
  simpa using hh

theorem le_cubeRank {D : Finset ℤ} {A : Set ℤ} {d : ℕ}
    (h : Cube d (A ∩ ↑D)) : d ≤ cubeRank D A := by
  classical
  unfold cubeRank
  apply Finset.le_sup (f := id)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have hh := cube_dim_le_card (cube_mono Set.inter_subset_right h)
    omega),h⟩

/-- Numerical budgets need not be sharp. Their growth is finite and explicit. -/
def level : ℕ → ℕ
  | 0 => 1
  | j+1 => max (level j) (4 * cost (level j))

def cap (j : ℕ) : ℕ := cubeCap (level j)

theorem level_pos (j : ℕ) : 1 ≤ level j := by
  induction j with
  | zero => decide
  | succ j ih => exact ih.trans (le_max_left _ _)

theorem level_dom (j : ℕ) : 4 * cost (level j) ≤ level (j+1) := le_max_right _ _

theorem level_mono_succ (j : ℕ) : level j ≤ level (j+1) := le_max_left _ _

/-- Every finite derivative of a dissociated set is contained in its
bounded affine hull. The stronger next-stage dissociation bound is enough
to preserve the previous one after inserting a point outside the hull. -/
theorem derivative_subset_hull (D H : Finset ℤ) (j : ℕ)
    (hH : Independent H (4 * cost (level j))) :
    derivative (↑D : Set ℤ) (cubeRank D) cap j (↑H : Set ℤ) ⊆ Hull H (level j) := by
  induction j generalizing H with
  | zero =>
    intro x hx
    exact mem_hull_of_mem (level_pos 0) hx
  | succ j ih =>
    intro x hx
    by_contra hn
    have hnext : Independent (insert x H) (4 * cost (level j)) :=
      insert_independent (hH.mono (by
        have hcost : cost (level j) ≤ cost (level (j+1)) := by
          unfold cost denom
          exact Nat.mul_le_mul (level_mono_succ j) (Nat.factorial_le (level_mono_succ j))
        omega)) (level_dom j) hn (level_pos (j+1))
    have hder := ih (insert x H) hnext
    have hbound : cubeRank D (derivative (↑D : Set ℤ) (cubeRank D) cap j
        (insert x (↑H : Set ℤ))) ≤ cap j := by
      apply cubeRank_le
      intro d hd
      have hh : Cube d (Hull (insert x H) (level j)) :=
        cube_mono (by simpa only [Finset.coe_insert] using hder) hd
      exact cube_hull_bound hnext hh
    exact not_lt_of_ge hbound hx.2

theorem derivative_empty (D : Finset ℤ) (j : ℕ) :
    derivative (↑D : Set ℤ) (cubeRank D) cap j ∅ = ∅ := by
  have h := derivative_subset_hull D ∅ j (empty_independent _)
  simpa only [Finset.coe_empty, empty_hull, Set.subset_empty_iff] using h

theorem cube_empty_survives (D : ℕ → Finset ℤ) :
    EmptySurvives (fun n => (↑(D n) : Set ℤ)) (fun n => cubeRank (D n)) cap := by
  intro j
  refine ⟨0,fun n hn => ?_⟩
  change cubeRank (D n) (derivative (↑(D n) : Set ℤ) (cubeRank (D n)) cap j ∅) ≤ cap j
  rw [derivative_empty, cubeRank_empty]
  exact Nat.zero_le _

end Formalizations.MeetingMADArithmetic

