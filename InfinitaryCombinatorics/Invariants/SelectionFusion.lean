import InfinitaryCombinatorics.Invariants.FiniteFibres

/-!
# Fusion with shrinking supports

The previous rows at each stage have size below 𝔭. The final sequence of
supports has size below 𝔱. In particular the final support is chosen
without invoking centered selection at size 𝔭.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Filter Cardinal

namespace FiniteSelection

variable {I : Type} [LinearOrder I] [WellFoundedLT I] {s : Set ℕ}

/-- Successive choices with a unary condition and coherence at every pair. -/
theorem build_family {Y : Type} [Nonempty Y] (Q : I → Y → Prop)
    (R : I → I → Y → Y → Prop)
    (step : ∀ i (v : Iio i → Y), (∀ j : Iio i, Q j (v j)) →
      (∀ j k : Iio i, j < k → R j k (v j) (v k)) →
      ∃ y, Q i y ∧ ∀ j : Iio i, R j i (v j) y) :
    ∃ f : I → Y, (∀ i, Q i (f i)) ∧ ∀ i j, i < j → R i j (f i) (f j) := by
  classical
  have pick (i : I) (v : Iio i → Y) :
      ∃ y, (∀ j : Iio i, Q j (v j)) → (∀ j k : Iio i, j < k → R j k (v j) (v k)) →
        Q i y ∧ ∀ j : Iio i, R j i (v j) y := by
    by_cases h : (∀ j : Iio i, Q j (v j)) ∧ ∀ j k : Iio i, j < k → R j k (v j) (v k)
    · obtain ⟨y,ok⟩ := step i v h.1 h.2
      exact ⟨y,fun _ _ => ok⟩
    exact ⟨Classical.arbitrary _,fun a b => (h ⟨a,b⟩).elim⟩
  let f : I → Y := wellFounded_lt.fix fun i g =>
    (pick i (fun j => g j j.property)).choose
  have good (i) : Q i (f i) ∧ ∀ j, j < i → R j i (f j) (f i) := by
    refine wellFounded_lt.induction (C := fun i =>
      Q i (f i) ∧ ∀ j, j < i → R j i (f j) (f i)) i ?_
    intro i ih
    have eq : f i = (pick i (fun j => f j)).choose := WellFounded.fix_eq _ _ _
    have z := (pick i (fun j => f j)).choose_spec (fun j => (ih j j.property).1)
      (fun j k h => (ih k k.property).2 j h)
    rw [← eq] at z
    exact ⟨z.1,fun j h => z.2 ⟨j,h⟩⟩
  exact ⟨f,fun i => (good i).1,fun i j => (good j).2 i⟩

private theorem common (hs : s.Infinite) (hi : #I < towerNumber)
    (A : I → Set ℕ) (ok : ∀ i, (A i).Infinite ∧ AlmostSubset (A i) s)
    (down : ∀ i j, i < j → AlmostSubset (A j) (A i)) :
    ∃ t : Set ℕ, t.Infinite ∧ AlmostSubset t s ∧ ∀ i, AlmostSubset t (A i) := by
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨s,hs,.refl _,fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨t,ht,below⟩ := weak_tower hi A (fun i => (ok i).1) down
    obtain ⟨i⟩ := h
    exact ⟨t,ht,(below i).trans (ok i).2,below⟩

variable {X : ℕ → Type} [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]

/-- Build a family on a single infinite support. To extend it at i it is
enough to meet each finite group of earlier requests eventually. -/
theorem fuse (hi : #I < towerNumber) (sm : ∀ i : I, #(Iio i) < pseudoIntersectionNumber)
    (hs : s.Infinite) (Q : I → ∀ n, X n → Prop)
    (R : I → I → ∀ n, X n → X n → Prop)
    (step : ∀ i (v : Iio i → ∀ n, X n) (t : Set ℕ), t.Infinite → AlmostSubset t s →
      (∀ j : Iio i, ∀ᶠ n in along t, Q j n (v j n)) →
      (∀ j k : Iio i, j < k → ∀ᶠ n in along t, R j k n (v j n) (v k n)) →
      ∀ u : Finset (Iio i), ∀ᶠ n in along t, ∃ x, Q i n x ∧ ∀ j ∈ u, R j i n (v j n) x) :
    ∃ t : Set ℕ, t.Infinite ∧ AlmostSubset t s ∧ ∃ v : I → ∀ n, X n,
      (∀ i, ∀ᶠ n in along t, Q i n (v i n)) ∧
      ∀ i j, i < j → ∀ᶠ n in along t, R i j n (v i n) (v j n) := by
  let Y := Set ℕ × (∀ n, X n)
  let good (i : I) (x : Y) := x.1.Infinite ∧ AlmostSubset x.1 s ∧
    ∀ᶠ n in along x.1, Q i n (x.2 n)
  let nextRow (i j : I) (x y : Y) := AlmostSubset y.1 x.1 ∧
    ∀ᶠ n in along y.1, R i j n (x.2 n) (y.2 n)
  have go (i : I) (v : Iio i → Y) (a : ∀ j : Iio i, good j (v j))
      (b : ∀ j k : Iio i, j < k → nextRow j k (v j) (v k)) :
      ∃ y, good i y ∧ ∀ j : Iio i, nextRow j i (v j) y := by
    obtain ⟨t,ht,ts,tv⟩ := common hs ((mk_set_le (Iio i)).trans_lt hi) (fun j => (v j).1)
      (fun j => ⟨(a j).1,(a j).2.1⟩) (fun j k h => (b j k h).1)
    have ex := step i (fun j => (v j).2) t ht ts
      (fun j => (a j).2.2.filter_mono (restrict (tv j)))
      (fun j k h => (b j k h).2.filter_mono (restrict (tv k)))
    obtain ⟨p,hp,pt,y,ok,e⟩ := finite_select (sm i) ht (Q i)
      (fun j n z => R j i n ((v j).2 n) z) ex
    exact ⟨⟨p,y⟩,⟨hp,pt.trans ts,ok⟩,fun j => ⟨pt.trans (tv j),e j⟩⟩
  obtain ⟨f,a,b⟩ := build_family good nextRow go
  obtain ⟨p,hp,ps,pf⟩ := common hs hi (fun i => (f i).1)
    (fun i => ⟨(a i).1,(a i).2.1⟩) (fun i j h => (b i j h).1)
  exact ⟨p,hp,ps,fun i => (f i).2,fun i => (a i).2.2.filter_mono (restrict (pf i)),
    fun i j h => (b i j h).2.filter_mono (restrict (pf j))⟩

end FiniteSelection
end InfinitaryCombinatorics.Invariants
