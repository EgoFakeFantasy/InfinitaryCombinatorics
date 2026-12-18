import InfinitaryCombinatorics.Invariants.SelectionCuts
import InfinitaryCombinatorics.Invariants.PairExtension

/-!
# Simultaneous interpolation subject to paired bounds

Choose one upper bound dᵢ of all markers per vertex i. For every edge
ij at least one of dᵢ and dⱼ stays below the given edge label. The
sets of admitted assignments at successive rows form a descending
chain even though the sets of marked vertices need not be nested.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Filter Cardinal

namespace FiniteSelection

open PairConstraint
variable {I : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
  {N : ℕ → ℕ} {s : Set ℕ}

theorem pair_bounds (hi : #I < towerNumber)
    (sm : ∀ i : I, #(Iio i) < pseudoIntersectionNumber)
    (hs : s.Infinite) (a : I → Path N) (c : I → I → Path N)
    (lt : ∀ i j, i < j → ∀ᶠ n in along s, a i n < a j n)
    (cross : ∀ k i j, ∀ᶠ n in along s, a k n ≤ c i j n) :
    ∃ t : Set ℕ, t.Infinite ∧ AlmostSubset t s ∧ ∃ d : I → Path N,
      (∀ i j, ∀ᶠ n in along t, a i n ≤ d j n) ∧
      ∀ i j, i < j → ∀ᶠ n in along t, min (d i n) (d j n) ≤ c i j n := by
  let X := fun n => State (Slot N n)
  let Q := fun i n (v : X n) => Valid (a i n) v
  let R := fun i j n (u v : X n) => Extends (a i n) (a j n) (c i j n) u v
  have step (i : I) (v : Iio i → ∀ n, X n) (p : Set ℕ) (_ : p.Infinite)
      (ps : AlmostSubset p s)
      (ok : ∀ j : Iio i, ∀ᶠ n in along p, Q j n (v j n))
      (rel : ∀ j k : Iio i, j < k → ∀ᶠ n in along p, R j k n (v j n) (v k n))
      (u : Finset (Iio i)) : ∀ᶠ n in along p, ∃ x, Q i n x ∧ ∀ j ∈ u, R j i n (v j n) x := by
    have data : ∀ᶠ n in along p, ∀ j ∈ u, Q j n (v j n) ∧
        a j n < a i n ∧ a i n ≤ c j i n :=
      (eventually_all_finset u).mpr fun j _ => (ok j).and
        (((lt j i j.property).and (cross i j i)).filter_mono (restrict ps))
    have edges : ∀ᶠ n in along p, ∀ j ∈ u, ∀ k ∈ u, j < k →
        a j n < a k n ∧ R j k n (v j n) (v k n) ∧ a i n ≤ c j k n := by
      apply (eventually_all_finset u).mpr
      intro j _
      apply (eventually_all_finset u).mpr
      intro k _
      by_cases h : j < k
      · exact (((lt j k h).filter_mono (restrict ps)).and
          ((rel j k h).and ((cross i j k).filter_mono (restrict ps)))).mono fun _ z _ => z
      exact Eventually.of_forall fun _ b => (h b).elim
    exact (data.and edges).mono fun n z => PairConstraint.extend u
      (fun j => a j n) (fun j => v j n) (a i n)
      (fun j k => c j k n) (fun j => c j i n) z.1 z.2
  obtain ⟨p,hp,ps,v,valid,rel⟩ := fuse hi sm hs Q R step
  let C := fun i n (d : Slot N n → Slot N n) => Admits (a i n) (v i n) d
  have down (i j) (h : i < j) : ∀ᶠ n in along p, ∀ d, C j n d → C i n d :=
    ((rel i j h).and ((lt i j h).filter_mono (restrict ps))).mono
      fun _ z _ b => z.1.restrict z.2.le b
  obtain ⟨t,ht,tp,d,ad⟩ := chain_select hi hp C
    (fun i => (valid i).mono fun _ b => ⟨_,b.holds⟩) down
  have ts := tp.trans ps
  refine ⟨t,ht,ts,fun j n => d n (a j n),?_,?_⟩
  · intro i j
    rcases lt_or_ge j i with h|h
    · apply ((ad i).and ((rel j i h).filter_mono (restrict tp))).mono
      intro n z
      exact z.2.old.symm.le.trans (z.1.1 (a j n))
    have le : ∀ᶠ n in along t, a i n ≤ a j n := by
      rcases h.eq_or_lt with rfl|b
      · exact Eventually.of_forall fun _ => le_rfl
      exact ((lt i j b).filter_mono (restrict ts)).mono fun _ z => z.le
    apply (le.and ((ad j).and ((valid j).filter_mono (restrict tp)))).mono
    intro n z
    exact z.1.trans (z.2.2.marked.symm.le.trans (z.2.1.1 (a j n)))
  intro i j h
  apply ((ad j).and (((rel i j h).filter_mono (restrict tp)).and
    ((lt i j h).filter_mono (restrict ts)))).mono
  intro n z
  exact (z.1.2 _ _ z.2.2 le_rfl).trans_eq z.2.1.label

end FiniteSelection
end InfinitaryCombinatorics.Invariants
