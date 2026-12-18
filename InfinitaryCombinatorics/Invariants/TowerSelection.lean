import InfinitaryCombinatorics.Invariants.Tower
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Finset.Max

/-!
# Selection over infinite subsets of the naturals

A weakly decreasing family can repeat a class modulo finite. Retaining
only the first member of each class recovers the strict tower convention.
The finite fibres below will let us change supports during a recursion.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Filter Cardinal

namespace FiniteSelection

variable {I X : Type} {s t : Set ℕ}

/-- The trace of the cofinite filter on a support. -/
def along (s : Set ℕ) : Filter ℕ := atTop ⊓ principal s

theorem along_iff {p : ℕ → Prop} :
    (∀ᶠ n in along s, p n) ↔ AlmostSubset s {n | p n} :=
  eventually_inf_principal.trans (eventually_atTop.trans almostSubset_iff_eventually.symm)

theorem restrict (h : AlmostSubset s t) : along s ≤ along t := by
  intro a ha
  exact along_iff.mpr (h.trans (along_iff.mp ha))

theorem on_support : ∀ᶠ n in along s, n ∈ s := along_iff.mpr (.refl _)

theorem later (k : ℕ) : ∀ᶠ n in along s, k ≤ n :=
  (eventually_ge_atTop k).filter_mono inf_le_left

theorem live (h : s.Infinite) : (along s).NeBot := by
  apply inf_principal_neBot_iff.mpr
  intro U hU
  obtain ⟨k,hk⟩ := mem_atTop_sets.mp hU
  obtain ⟨n,hn,ge⟩ := h.exists_notMem_finite (finite_lt_nat k)
  exact ⟨n,hk n (le_of_not_gt ge),hn⟩

/-- Remove repetitions without assuming that the order type is a cardinal. -/
theorem weak_tower [LinearOrder I] [WellFoundedLT I] (hi : #I < towerNumber)
    (A : I → Set ℕ) (inf : ∀ i, (A i).Infinite)
    (down : ∀ i j, i < j → AlmostSubset (A j) (A i)) :
    ∃ s : Set ℕ, s.Infinite ∧ ∀ i, AlmostSubset s (A i) := by
  let D := {i | ∀ j, j < i → ¬ AlmostSubset (A j) (A i)}
  have covers (i : I) : ∃ j : D, AlmostSubset (A j) (A i) := by
    let U := {j | AlmostSubset (A j) (A i)}
    have hU : U.Nonempty := ⟨i,.refl _⟩
    let j := wellFounded_lt.min U hU
    have hj : AlmostSubset (A j) (A i) := wellFounded_lt.min_mem U hU
    exact ⟨⟨j,fun k hk sub => wellFounded_lt.not_lt_min U
      (show k ∈ U from sub.trans hj) hk⟩,hj⟩
  let f : D → Set ℕ := fun i => A i
  have chain : TowerChain f :=
    ⟨fun i => inf i,fun i j h => ⟨down i j h,j.property i h⟩⟩
  by_cases h : ∃ x, PseudoIntersection (range f) x
  · obtain ⟨x,hx,sub⟩ := h
    refine ⟨x,hx,fun i => ?_⟩
    obtain ⟨j,hj⟩ := covers i
    exact (sub _ (mem_range_self j)).trans hj
  have ht : Tower (range f) := ⟨⟨D,inferInstance,inferInstance,f,chain,rfl⟩,h⟩
  exact (hi.not_ge ((minimumSize_le ht).trans (mk_range_le.trans (mk_set_le D)))).elim

private theorem pull {f : X → ℕ} (inj : Function.Injective f) {p : Set ℕ} {A : Set X}
    (h : AlmostSubset p (f '' A)) : AlmostSubset (f ⁻¹' p) A := by
  apply (h.preimage inj.injOn).subset
  rintro x ⟨hx,no⟩
  refine ⟨hx,?_⟩
  rintro ⟨y,hy,e⟩
  exact no (inj e ▸ hy)

private theorem live_pull {f : X → ℕ} {p : Set ℕ} {A : Set X}
    (h : AlmostSubset p (f '' A)) (hp : p.Infinite) : (f ⁻¹' p).Infinite := by
  have h' : (p ∩ f '' A).Infinite := ((AlmostSubset.refl p).inter h).infinite hp
  exact (h'.preimage (inter_subset_right.trans (image_subset_range _ _))).mono
    (preimage_mono inter_subset_left)

theorem countable_chain [Countable X] [Nonempty I] [LinearOrder I] [WellFoundedLT I]
    (hi : #I < towerNumber) (A : I → Set X) (inf : ∀ i, (A i).Infinite)
    (down : ∀ i j, i < j → AlmostSubset (A j) (A i)) :
    ∃ B : Set X, B.Infinite ∧ ∀ i, AlmostSubset B (A i) := by
  obtain ⟨f,inj⟩ := Countable.exists_injective_nat X
  have dec (i j) (h : i < j) : AlmostSubset (f '' A j) (f '' A i) := by
    apply ((down i j h).image f).subset
    rintro _ ⟨⟨x,hx,rfl⟩,no⟩
    exact ⟨x,⟨hx,fun hi => no (mem_image_of_mem _ hi)⟩,rfl⟩
  obtain ⟨p,hp,ok⟩ := weak_tower hi (fun i => f '' A i)
    (fun i => (inf i).image inj.injOn) dec
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨_,live_pull (ok i) hp,fun j => pull inj (ok j)⟩

theorem countable_centered [Countable X] [Nonempty I] (hi : #I < pseudoIntersectionNumber)
    (A : I → Set X) (inf : ∀ u : Finset I, {x | ∀ i ∈ u, x ∈ A i}.Infinite) :
    ∃ B : Set X, B.Infinite ∧ ∀ i, AlmostSubset B (A i) := by
  classical
  obtain ⟨f,inj⟩ := Countable.exists_injective_nat X
  let B := fun i => f '' A i
  have hc : R0.Centered (range B) := by
    intro F sub fin _
    have := fin.fintype
    choose g hg using fun a : F => sub a.property
    apply ((inf (Finset.univ.image g)).image inj.injOn).mono
    rintro _ ⟨x,hx,rfl⟩
    apply mem_iInter₂.mpr
    intro a ha
    rw [← show B (g ⟨a,ha⟩) = a from hg _]
    exact mem_image_of_mem f (hx (g ⟨a,ha⟩) (Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,rfl⟩))
  by_cases h : ∃ p, PseudoIntersection (range B) p
  · obtain ⟨p,hp,ok⟩ := h
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨_,live_pull (ok _ (mem_range_self i)) hp,fun j => pull inj (ok _ (mem_range_self j))⟩
  have hw : PseudoWitness (range B) := ⟨hc,h⟩
  exact (hi.not_ge ((minimumSize_le hw).trans mk_range_le)).elim

end FiniteSelection
end InfinitaryCombinatorics.Invariants
