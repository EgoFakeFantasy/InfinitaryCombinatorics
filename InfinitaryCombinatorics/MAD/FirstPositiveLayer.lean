import InfinitaryCombinatorics.MAD.ChainPIdeal
import InfinitaryCombinatorics.MAD.ModuloPPlus
import InfinitaryCombinatorics.Filters.Blass

/-!
# Following the first positive layer

A set follows a layer when it is almost contained there and meets
each earlier layer only finitely. A countable initial segment lets us
represent this condition by one decreasing sequence. For a P⁺ ideal,
the first positive pullback gives a positive subset following its layer.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal

/-- No monotonicity or disjointness of the given layers is assumed. -/
def FollowsLayer {X : Type} [LinearOrder X] (D : X → Set ℕ) (i : X) (s : Set ℕ) : Prop :=
  AlmostSubset s (D i) ∧ ∀ j < i, (s ∩ D j).Finite

variable {X : Type} [LinearOrder X] {D : X → Set ℕ} {i j : X} {s t : Set ℕ}

theorem FollowsLayer.inter_finite (hs : FollowsLayer D i s) (ht : FollowsLayer D j t)
    (ne : i ≠ j) : (s ∩ t).Finite := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · apply (hs.1.union (ht.2 i lt)).subset
    rintro x ⟨hx,hy⟩
    by_cases h : x ∈ D i
    · exact Or.inr ⟨hy,h⟩
    exact Or.inl ⟨hx,h⟩
  apply (ht.1.union (hs.2 j gt)).subset
  rintro x ⟨hx,hy⟩
  by_cases h : x ∈ D j
  · exact Or.inr ⟨hx,h⟩
  exact Or.inl ⟨hy,h⟩

/-- Enumerate the earlier layers by an injection, so the empty initial
segment and the finite initial segments use the same construction. -/
theorem followsLayer_chain (D : X → Set ℕ) (i : X) (count : (Iio i).Countable) :
    ∃ A : ℕ → Set ℕ, Antitone A ∧
      ∀ s, FollowsLayer D i s ↔ (chainPIdeal A).Small (· ∈ s) := by
  have : Countable (Iio i) := count.to_subtype
  obtain ⟨e,inj⟩ := Countable.exists_injective_nat (Iio i)
  let T (n : ℕ) := {j : Iio i | e j < n}
  have fin (n : ℕ) : (T n).Finite := (finite_lt_nat n).preimage inj.injOn
  let A (n : ℕ) := D i \ ⋃ j ∈ T n, D j.val
  refine ⟨A,?_,fun s => ?_⟩
  · intro m n le x hx
    refine ⟨hx.1,fun h => hx.2 ?_⟩
    obtain ⟨j,mj,mx⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨j,(show e j < m from mj).trans_le le,mx⟩
  rw [chainPIdeal_small]
  constructor
  · intro hs n
    have part : (⋃ j ∈ T n, s ∩ D j.val).Finite :=
      (fin n).biUnion fun j _ => hs.2 j.val j.property
    apply (hs.1.union part).subset
    rintro x ⟨hx,miss⟩
    by_cases m : x ∈ ⋃ j ∈ T n, D j.val
    · obtain ⟨j,mj,mx⟩ := mem_iUnion₂.mp m
      exact Or.inr (mem_iUnion₂.mpr ⟨j,mj,hx,mx⟩)
    exact Or.inl ⟨hx,fun h => miss ⟨h,m⟩⟩
  intro h
  refine ⟨(h 0).subset fun _ m => ⟨m.1,fun ha => m.2 ha.1⟩,fun j lt => ?_⟩
  let b : Iio i := ⟨j,lt⟩
  exact (h (e b + 1)).subset fun _ m =>
    ⟨m.1,fun ha => ha.2 (mem_iUnion₂.mpr ⟨b,Nat.lt_succ_self _,m.2⟩)⟩

variable [WellFoundedLT X] {J : SetIdeal ℕ} {p : ℕ → ℕ} {Y : Set ℕ}

/-- Only the reverse implication uses finite fibers, to pull back the
finite errors in the almost inclusion of the image. -/
theorem first_positive_layer (count : ∀ i : X, (Iio i).Countable)
    (hj : Admissible J) (hplus : PositivePseudointersections J) (hp : FiniteToOne p) :
    (∃ i, Positive J (Y ∩ p ⁻¹' D i)) ↔
      ∃ i, ∃ Z ⊆ Y, Positive J Z ∧ FollowsLayer D i (p '' Z) := by
  constructor
  · intro hit
    let U := {i | Positive J (Y ∩ p ⁻¹' D i)}
    have ne : U.Nonempty := hit
    let i := wellFounded_lt.min U ne
    let f (j : X) := Y ∩ p ⁻¹' D j
    have small : SmallFamily J (f '' Iio i) := by
      rintro _ ⟨j,lt,rfl⟩
      by_contra pos
      exact (show j < i from lt).not_ge (WellFoundedLT.min_le (s := U) (x := j) pos)
    have first : Positive (MADTheory.generatedMod J (f '' Iio i)) (f i) := by
      rw [MADTheory.generatedMod_eq_of_smallFamily small]
      exact wellFounded_lt.min_mem U ne
    obtain ⟨Z,sub,pos,thin⟩ := MADTheory.refine_fin_inter_of_countable hj hplus
      ((count i).image f) first
    refine ⟨i,Z,sub.trans inter_subset_left,pos,almostSubset_of_subset ?_,fun j lt => ?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (sub hx).2
    apply ((thin (f j) (mem_image_of_mem f lt)).image p).subset
    rintro _ ⟨⟨x,hx,rfl⟩,m⟩
    exact ⟨x,⟨hx,(sub hx).1,m⟩,rfl⟩
  rintro ⟨i,Z,sub,pos,follow⟩
  refine ⟨i,fun small => pos ?_⟩
  apply J.subset_small (J.union_small small (hj.finite_small (hp _ follow.1)))
  intro x hx
  by_cases m : p x ∈ D i
  · exact Or.inl ⟨sub hx,m⟩
  exact Or.inr ⟨mem_image_of_mem p hx,m⟩

end InfinitaryCombinatorics.SetIdeal
