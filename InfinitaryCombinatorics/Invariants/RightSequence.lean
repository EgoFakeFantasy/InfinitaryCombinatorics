import InfinitaryCombinatorics.Invariants.SelectionCuts

/-!
# Cofinality of the right side

Order the upper constraints by eventual comparison on a common support.
Two cases can be disposed of immediately, including the possibility of
a last member of the decreasing sequence.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Filter Cardinal

namespace FiniteSelection

variable {I : Type} [Nonempty I] {N : ℕ → ℕ} {s : Set ℕ}

/-- Choose a decreasing coinitial sequence of minimal length for a total
preorder. The elements at successive stages need not be distinct. -/
theorem right_sequence (R : I → I → Prop)
    (trans : ∀ {i j k}, R i j → R j k → R i k)
    (total : ∀ i j, R i j ∨ R j i) :
    ∃ κ : Cardinal.{0}, κ ≤ #I ∧ ∃ e : κ.ord.ToType → I,
      (∀ i, ∃ j, R (e j) i) ∧ ∀ i j, i ≤ j → R (e j) (e i) := by
  let co := fun A : Set I => ∀ i, ∃ j ∈ A, R j i
  have refl (i) := (total i i).elim id id
  obtain ⟨A,hA,eq⟩ := minimumSize_attained (P := co)
    ⟨univ,fun i => ⟨i,mem_univ _,refl i⟩⟩
  let K := (#A).ord.ToType
  obtain ⟨g⟩ : Nonempty (K ≃ A) := Cardinal.eq.mp (mk_ord_toType _)
  let Q := fun i x => R x (g i)
  let S := fun (_ _ : K) (x y : I) => R y x
  have step (i : K) (v : Iio i → I) : ∃ y, Q i y ∧ ∀ j : Iio i, S j i (v j) y := by
    have small : #(range v) < #A := mk_range_le.trans_lt
      ((mk_Iio_lt i (by rw [mk_ord_toType,Ordinal.type_toType])).trans_eq (mk_ord_toType _))
    have no : ¬ co (range v) := fun h => small.not_ge (eq.le.trans (minimumSize_le h))
    unfold co at no
    push Not at no
    obtain ⟨y,hy⟩ := no
    have below (j) : R y (v j) := (total y _).resolve_right (hy (v j) (mem_range_self j))
    rcases total y (g i) with a|a
    · exact ⟨y,a,below⟩
    exact ⟨g i,refl _,fun j => trans a (below j)⟩
  obtain ⟨e,ok,le⟩ := build_family Q S (fun i v _ _ => step i v)
  refine ⟨#A,mk_set_le A,e,?_,?_⟩
  · intro i
    obtain ⟨j,hj,r⟩ := hA i
    obtain ⟨k,hk⟩ := g.surjective ⟨j,hj⟩
    have ex : R (e k) (g k) := ok k
    rw [hk] at ex
    exact ⟨k,trans ex r⟩
  intro i j ij
  rcases ij.eq_or_lt with rfl|h
  · exact refl _
  exact le i j h

/-- With equally long sides the closed intervals already form a chain. -/
theorem balanced [LinearOrder I] [WellFoundedLT I]
    (hi : #I < towerNumber) (hs : s.Infinite) (a r : I → Path N)
    (lt : ∀ i j, i < j → ∀ᶠ n in along s, a i n < a j n)
    (cross : ∀ i j, ∀ᶠ n in along s, a i n ≤ r j n)
    (e : I → I) (co : ∀ i, ∃ j, ∀ᶠ n in along s, r (e j) n ≤ r i n)
    (down : ∀ i j, i ≤ j → ∀ᶠ n in along s, r (e j) n ≤ r (e i) n) :
    Interpolates s a r := by
  let C := fun i n (x : Slot N n) => a i n ≤ x ∧ x ≤ r (e i) n
  have nested (i j) (ij : i < j) : ∀ᶠ n in along s, ∀ x, C j n x → C i n x :=
    ((lt i j ij).and (down i j ij.le)).mono fun _ z _ h =>
      ⟨z.1.le.trans h.1,h.2.trans z.2⟩
  obtain ⟨t,ht,ts,d,hit⟩ := chain_select hi hs C
    (fun i => (cross i (e i)).mono fun _ h => ⟨_,le_rfl,h⟩) nested
  refine ⟨t,ht,ts,d,fun i => (hit i).mono fun _ h => h.1,fun i => ?_⟩
  obtain ⟨j,hj⟩ := co i
  exact ((hit j).and (hj.filter_mono (restrict ts))).mono fun _ h => h.1.2.trans h.2

/-- Finite coinitiality gives a least right endpoint. -/
theorem finite_end {κ : Cardinal.{0}} (hk : κ < ℵ₀)
    (hs : s.Infinite) (a r : I → Path N)
    (cross : ∀ i j, ∀ᶠ n in along s, a i n ≤ r j n)
    (e : κ.ord.ToType → I) (co : ∀ i, ∃ j, ∀ᶠ n in along s, r (e j) n ≤ r i n)
    (down : ∀ i j, i ≤ j → ∀ᶠ n in along s, r (e j) n ≤ r (e i) n) :
    Interpolates s a r := by
  classical
  have hf : Finite κ.ord.ToType := lt_aleph0_iff_finite.mp ((mk_ord_toType _).trans_lt hk)
  let := Fintype.ofFinite κ.ord.ToType
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j,_⟩ := co i
  have u : (Finset.univ : Finset κ.ord.ToType).Nonempty := ⟨j,Finset.mem_univ _⟩
  let m := Finset.univ.max' u
  refine ⟨s,hs,.refl _,r (e m),fun i => cross i _,fun l => ?_⟩
  obtain ⟨k,hk'⟩ := co l
  exact ((down k m (Finset.le_max' _ _ (Finset.mem_univ k))).and hk').mono fun _ h =>
    h.1.trans h.2

end FiniteSelection
end InfinitaryCombinatorics.Invariants
