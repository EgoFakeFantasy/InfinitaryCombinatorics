import InfinitaryCombinatorics.MAD.WeakTightBorel

/-!
# A Borel weak P-ideal from refinements of a countable family

The countable rows below suffice for the Cohen part of Proposition 30(3)
of Brendle–Guzmán–Hrušák–Raghavan (arXiv:2206.14936). No closure of
the family under intersections or under taking tails is assumed.
-/

namespace InfinitaryCombinatorics.SetIdeal

open Set MeasureTheory

variable {R : Set (Set ℕ)} {J : SetIdeal ℕ}

/-- Each row has a refinement in the family meeting the argument finitely. -/
def sparseOn (R : Set (Set ℕ)) : SetIdeal ℕ where
  Small p := ∀ x ∈ R, ∃ y ∈ R, y ⊆ x ∧ {i ∈ y | p i}.Finite
  empty_small := fun x hx => ⟨x,hx,Subset.rfl,finite_empty.subset (fun _ hi => hi.2)⟩
  subset_small h sub := by
    intro x hx
    obtain ⟨y,hy,l,f⟩ := h x hx
    exact ⟨y,hy,l,f.subset fun i hi => ⟨hi.1,sub i hi.2⟩⟩
  union_small h k := by
    intro x hx
    obtain ⟨y,hy,l,f⟩ := h x hx
    obtain ⟨z,hz,m,g⟩ := k y hy
    refine ⟨z,hz,m.trans l,(f.union g).subset ?_⟩
    rintro i ⟨hi,p|q⟩
    · exact .inl ⟨m hi,p⟩
    · exact .inr ⟨hi,q⟩

theorem sparseOn_small (R : Set (Set ℕ)) (a : Set ℕ) :
    (sparseOn R).Small (· ∈ a) ↔ ∀ x ∈ R, ∃ y ∈ R, y ⊆ x ∧ (y ∩ a).Finite := Iff.rfl

theorem sparseOn_admissible (ne : R.Nonempty) (inf : ∀ x ∈ R, x.Infinite) :
    Admissible (sparseOn R) := by
  constructor
  · intro small
    obtain ⟨x,hx⟩ := ne
    obtain ⟨y,hy,_,f⟩ := small x hx
    exact inf _ hy (f.subset fun _ hi => ⟨hi,trivial⟩)
  · exact fun n x hx => ⟨x,hx,Subset.rfl,(finite_singleton n).subset fun _ hi => hi.2⟩

theorem sparseOn_borel (hc : R.Countable) : MeasurableSet (codes (sparseOn R)) := by
  letI : Countable R := hc.to_subtype
  let test (y : Set ℕ) := {v : ℕ → Bool | {i ∈ y | v i = true}.Finite}
  have good (y : Set ℕ) : MeasurableSet (test y) := by
    apply finite_test (fun v i => i ∈ y ∧ v i = true)
    intro i
    by_cases hi : i ∈ y
    · simp only [hi,true_and]
      exact ((isOpen_discrete ({true} : Set Bool)).preimage
        (show Continuous (fun x : ℕ → Bool => x i) from continuous_apply _)).measurableSet
    · simp [hi]
  have eq : codes (sparseOn R) =
      ⋂ x : R, ⋃ y : R, ⋃ _ : y.val ⊆ x.val, test y.val := by
    ext v
    constructor
    · intro h
      refine mem_iInter.mpr fun x => ?_
      obtain ⟨y,hy,l,f⟩ := h x.val x.property
      exact mem_iUnion₂.mpr ⟨⟨y,hy⟩,l,f⟩
    · intro h x hx
      obtain ⟨y,l,f⟩ := mem_iUnion₂.mp (mem_iInter.mp h (⟨x,hx⟩ : R))
      exact ⟨y.val,y.property,l,f⟩
  rw [eq]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun y =>
    MeasurableSet.iUnion fun _ => good y.val

/-- Visit each row cofinally often, avoiding the first n cells at step n. -/
theorem sparseOn_weakP (ne : R.Nonempty) (hc : R.Countable)
    (inf : ∀ x ∈ R, x.Infinite) : WeakPIdeal (sparseOn R) := by
  intro r hr
  obtain ⟨e,he⟩ := hc.exists_eq_range ne
  have step (n : ℕ) : ∃ i ∈ e (Nat.unpair n).1, n < r i := by
    have small := small_finite_fibers hr (finite_le_nat n)
    obtain ⟨y,hy,l,f⟩ := small (e (Nat.unpair n).1) (by rw [he]; exact mem_range_self _)
    obtain ⟨i,hi,out⟩ := ((inf _ hy).diff f).nonempty
    exact ⟨i,l hi,lt_of_not_ge fun h => out ⟨hi,h⟩⟩
  choose p mem big using step
  refine ⟨range p,?_,fun i => ((finite_lt_nat i).image p).subset ?_⟩
  · intro small
    obtain ⟨x,hx⟩ := ne
    obtain ⟨y,hy,_,f⟩ := small x hx
    obtain ⟨b,hb⟩ := (f.image r).bddAbove
    rw [he] at hy
    obtain ⟨m,rfl⟩ := hy
    let n := Nat.pair m b
    have l : r (p n) ≤ b := hb (mem_image_of_mem _ (show p n ∈ {i ∈ e m | i ∈ range p}
      from ⟨by simpa only [n,Nat.unpair_pair] using mem n,mem_range_self _⟩))
    exact (not_lt_of_ge l) ((Nat.right_le_pair m b).trans_lt (big n))
  · rintro _ ⟨⟨n,rfl⟩,h⟩
    exact ⟨n,(big n).trans_eq h,rfl⟩

/-- Only refinements of one chosen row must be hit. -/
def DenseHit (J : SetIdeal ℕ) : Prop :=
  ∀ R : Set (Set ℕ), R.Nonempty → R.Countable → (∀ x ∈ R, x.Infinite) →
    ∃ a : Set ℕ, J.Small (· ∈ a) ∧ ∃ x ∈ R, ∀ y ∈ R, y ⊆ x → (y ∩ a).Infinite

theorem BorelSquareLike.denseHit (h : BorelSquareLike J) : DenseHit J := by
  intro R ne hc inf
  by_contra bad
  apply h _ (sparseOn_admissible ne inf) (sparseOn_borel hc) (sparseOn_weakP ne hc inf).not_finiteSquare
  refine ⟨id,fun a ha x hx => ?_⟩
  by_contra miss
  exact bad ⟨a,ha,x,hx,fun y hy l f => miss ⟨y,hy,l,f⟩⟩

theorem FiniteSquareLike.denseHit (h : FiniteSquareLike J) : DenseHit J :=
  h.borel.denseHit

end InfinitaryCombinatorics.SetIdeal
