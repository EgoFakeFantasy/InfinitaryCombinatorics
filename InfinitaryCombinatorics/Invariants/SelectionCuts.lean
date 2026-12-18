import InfinitaryCombinatorics.Invariants.SelectionTables

/-!
# Pseudointersections and cuts on finite intervals

Each requirement has a last column through which it holds without a
break. These columns supply the right side of the interpolation problem.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Filter Cardinal

namespace FiniteSelection

variable {I : Type} {N : ℕ → ℕ} {s : Set ℕ}

abbrev Path (N : ℕ → ℕ) := ∀ n, Slot N n

/-- A cut here has to resist interpolation even on a thinner support.
No linear order on the whole reduced product is assumed. -/
def Interpolates (s : Set ℕ) (a r : I → Path N) : Prop :=
  ∃ t : Set ℕ, t.Infinite ∧ AlmostSubset t s ∧ ∃ d : Path N,
    (∀ i, ∀ᶠ n in along t, a i n ≤ d n) ∧ ∀ j, ∀ᶠ n in along t, d n ≤ r j n

private theorem ceiling {n : ℕ} (a : Fin (n+1)) (Q : Fin (n+1) → Prop) :
    ∃ r, Q a → (∀ k, a ≤ k → k ≤ r → Q k) ∧
      ∀ b, (∀ k, a ≤ k → k ≤ b → Q k) → b ≤ r := by
  classical
  by_cases ha : Q a
  · let U := Finset.univ.filter fun b => ∀ k, a ≤ k → k ≤ b → Q k
    have hu : U.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun k p q => by
      rw [le_antisymm q p]; exact ha⟩⟩
    exact ⟨U.max' hu,fun _ => ⟨(Finset.mem_filter.mp (U.max'_mem hu)).2,
      fun b hb => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)⟩⟩
  exact ⟨a,fun h => (ha h).elim⟩

variable [LinearOrder I] [WellFoundedLT I] [Nonempty I]
  {X : ℕ → Type} [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]

theorem select_of_interpolation (hi : #I < towerNumber)
    (sm : ∀ i : I, #(Iio i) < pseudoIntersectionNumber)
    (hs : s.Infinite) (P : I → ∀ n, X n → Prop)
    (ok : ∀ u : Finset I, ∀ᶠ n in along s, ∃ x, ∀ i ∈ u, P i n x)
    (interp : ∀ {N : ℕ → ℕ} (t : Set ℕ), t.Infinite → ∀ a r : I → Path N,
      (∀ i j, i < j → ∀ᶠ n in along t, a i n < a j n) →
      (∀ i j, ∀ᶠ n in along t, a i n ≤ r j n) → Interpolates t a r) :
    ∃ p : Set ℕ, p.Infinite ∧ AlmostSubset p s ∧
      ∃ x : ∀ n, X n, ∀ i, ∀ᶠ n in along p, P i n (x n) := by
  obtain ⟨N,a,inc⟩ := markers hi
  obtain ⟨u,hu,us,f,start,ext⟩ := tables hi sm hs P ok a
    (fun i j h => (inc i j h).filter_mono inf_le_left)
  obtain ⟨t,ht,tu,v,hit⟩ := read_tables hi hu P a
    (fun i j h => (inc i j h).filter_mono inf_le_left) f start ext
  choose r bound using fun (i : I) (n : ℕ) => ceiling (a i n) (fun k => P i n (v n k))
  have init (i) : ∀ᶠ n in along t, P i n (v n (a i n)) :=
    (hit i i).mono fun _ h => h _ le_rfl le_rfl
  have cross (i j) : ∀ᶠ n in along t, a i n ≤ r j n :=
    ((init j).and (hit j i)).mono fun n h => (bound j n h.1).2 _ h.2
  obtain ⟨p,hp,pt,d,left,right⟩ := interp t ht a r
    (fun i j h => (inc i j h).filter_mono inf_le_left) cross
  refine ⟨p,hp,pt.trans (tu.trans us),fun n => v n (d n),fun i => ?_⟩
  exact (((init i).filter_mono (restrict pt)).and ((left i).and (right i))).mono
    fun n h => (bound i n h.1).1 _ h.2.1 h.2.2

end FiniteSelection
end InfinitaryCombinatorics.Invariants
