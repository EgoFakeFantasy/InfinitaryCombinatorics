import InfinitaryCombinatorics.Invariants.FiniteMarkers

/-!
# From centered selection to interpolation

The table grows by copying the longest of finitely many requested
prefixes and filling the rest with one common value. At a limit the
request is still finite on each test. Compare Ulrich, Theorem 2.4.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Filter Cardinal

namespace FiniteSelection

variable {I : Type} [LinearOrder I] [WellFoundedLT I]
  {X : ℕ → Type} [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
  {s : Set ℕ} {N : ℕ → ℕ}

abbrev Slot (N : ℕ → ℕ) (n : ℕ) := Fin (N n + 1)

/-- After row i is installed, its constraint holds throughout the
interval from its marker up to any later marker. -/
theorem tables (hi : #I < towerNumber) (sm : ∀ i : I, #(Iio i) < pseudoIntersectionNumber)
    (hs : s.Infinite) (P : I → ∀ n, X n → Prop)
    (ok : ∀ u : Finset I, ∀ᶠ n in along s, ∃ x, ∀ i ∈ u, P i n x)
    (a : I → ∀ n, Slot N n) (lt : ∀ i j, i < j → ∀ᶠ n in along s, a i n < a j n) :
    ∃ t : Set ℕ, t.Infinite ∧ AlmostSubset t s ∧
      ∃ f : I → ∀ n, Slot N n → X n, (∀ i, ∀ᶠ n in along t, P i n (f i n (a i n))) ∧
        ∀ i j, i < j → ∀ᶠ n in along t,
          (∀ k ≤ a i n, f j n k = f i n k) ∧
          ∀ k, a i n ≤ k → k ≤ a j n → P i n (f j n k) := by
  classical
  let Q (i : I) (n : ℕ) (v : Slot N n → X n) := P i n (v (a i n))
  let R (i j : I) (n : ℕ) (u v : Slot N n → X n) :=
    (∀ k ≤ a i n, v k = u k) ∧ ∀ k, a i n ≤ k → k ≤ a j n → P i n (v k)
  apply fuse hi sm hs Q R
  intro i v t _ ts good rel u
  have hit := (ok (insert i (u.image Subtype.val))).filter_mono (restrict ts)
  by_cases h : u.Nonempty
  · let m := u.max' h
    have old : ∀ᶠ n in along t, ∀ j ∈ u, a j n ≤ a m n ∧
        R j m n (v j n) (v m n) := by
      apply (eventually_all_finset u).mpr
      intro j hj
      rcases (show j ≤ m from Finset.le_max' _ _ hj).eq_or_lt with e | b
      · subst j
        apply (good m).mono
        intro n hn
        exact ⟨le_rfl,fun _ _ => rfl,fun k p q => by rw [le_antisymm q p]; exact hn⟩
      exact (((lt j m b).filter_mono (restrict ts)).and (rel j m b)).mono fun _ r =>
        ⟨r.1.le,r.2⟩
    apply (old.and (hit.and ((lt m i m.property).filter_mono (restrict ts)))).mono
    rintro n ⟨past,⟨x,hx⟩,later'⟩
    let w := fun k : Slot N n => if k ≤ a m n then v m n k else x
    refine ⟨w,?_,?_⟩
    · change P i n (w (a i n))
      rw [show w (a i n) = x from ite_eq_right later'.not_ge]
      exact hx i (Finset.mem_insert_self _ _)
    intro j hj
    obtain ⟨l,same,run⟩ := past j hj
    refine ⟨fun k h => (ite_eq_left (h.trans l)).trans (same k h),?_⟩
    intro k b _
    by_cases km : k ≤ a m n
    · rw [show w k = v m n k from ite_eq_left km]
      exact run k b km
    rw [show w k = x from ite_eq_right km]
    exact hx j (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,hj,rfl⟩))
  apply hit.mono
  rintro n ⟨x,hx⟩
  exact ⟨fun _ => x,hx i (Finset.mem_insert_self _ _),fun j hj => (h ⟨j,hj⟩).elim⟩

/-- Take one common continuation of the coherent prefixes. -/
theorem read_tables [Nonempty I] (hi : #I < towerNumber) (hs : s.Infinite)
    (P : I → ∀ n, X n → Prop) (a : I → ∀ n, Slot N n)
    (lt : ∀ i j, i < j → ∀ᶠ n in along s, a i n < a j n)
    (f : I → ∀ n, Slot N n → X n)
    (start : ∀ i, ∀ᶠ n in along s, P i n (f i n (a i n)))
    (ext : ∀ i j, i < j → ∀ᶠ n in along s,
      (∀ k ≤ a i n, f j n k = f i n k) ∧
      ∀ k, a i n ≤ k → k ≤ a j n → P i n (f j n k)) :
    ∃ t : Set ℕ, t.Infinite ∧ AlmostSubset t s ∧
      ∃ v : ∀ n, Slot N n → X n, ∀ i j, ∀ᶠ n in along t,
        ∀ k, a i n ≤ k → k ≤ a j n → P i n (v n k) := by
  let C (i : I) (n : ℕ) (w : Slot N n → X n) := ∀ k ≤ a i n, w k = f i n k
  have down (i j) (h : i < j) : ∀ᶠ n in along s, ∀ w, C j n w → C i n w :=
    ((lt i j h).and (ext i j h)).mono fun n z w hw k hk =>
      (hw k (hk.trans z.1.le)).trans (z.2.1 k hk)
  obtain ⟨t,ht,ts,v,agree⟩ := chain_select hi hs C
    (fun i => Eventually.of_forall fun n => ⟨f i n,fun _ _ => rfl⟩) down
  refine ⟨t,ht,ts,v,fun i j => ?_⟩
  rcases lt_trichotomy i j with h|rfl|h
  · apply ((agree j).and ((ext i j h).filter_mono (restrict ts))).mono
    intro n z k a' b
    rw [z.1 k b]
    exact z.2.2 k a' b
  · apply ((agree i).and ((start i).filter_mono (restrict ts))).mono
    intro n z k a' b
    rw [z.1 k b,le_antisymm b a']
    exact z.2
  exact ((lt j i h).filter_mono (restrict ts)).mono fun _ z _ a' b =>
    (z.not_ge (a'.trans b)).elim

end FiniteSelection
end InfinitaryCombinatorics.Invariants
