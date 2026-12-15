import InfinitaryCombinatorics.MAD.Tight
import InfinitaryCombinatorics.MAD.FinIntersectionExtension
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Thin selectors for stationary fin-intersection tests

Countable stages of Corral–Rodrigues, arXiv:2309.03405, Theorems 8
and 10. A wide partition is not necessary: we use disjoint finite blocks
and allow points outside them. Prescribed traces will be exact.
-/

namespace InfinitaryCombinatorics.MADTheory.TraceTest
open Set Cardinal Invariants

variable {A T : Set (Set ℕ)} {a : Set ℕ} {C : FinSequence ℕ}

def Wide (C : FinSequence ℕ) : Prop :=
  ∀ n, ∃ g : Fin (n+1) → ℕ, Function.Injective g ∧ ∀ i, g i ∈ C.block n

def Thin (C : FinSequence ℕ) (a : Set ℕ) : Prop :=
  ∀ n, (a ∩ C.block n).Subsingleton

theorem exists_wide : ∃ C : FinSequence ℕ, Wide C := by
  let g (n) (i : Fin (n+1)) := Nat.pair n i
  have dis (n m) (ne : n ≠ m) : Disjoint (range (g n)) (range (g m)) := by
    apply disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,e⟩
    exact ne (Nat.pair_eq_pair.mp e.symm).1
  exact ⟨⟨fun n => range (g n),fun _ => finite_range _,fun _ => range_nonempty _,dis⟩,
    fun n => ⟨g n,fun _ _ e => Fin.ext (Nat.pair_eq_pair.mp e).2,fun _ => mem_range_self _⟩⟩

theorem realize (hw : Wide C) (ht : ∀ b ∈ A, Thin C b) (hc : A.Countable)
    (S : Set ℕ) (hs : S.Infinite) :
    ∃ b, b.Infinite ∧ b ∈ Orthogonal A ∧ Thin C b ∧ R0.trace C b = S := by
  classical
  have enum : ∃ f : ℕ → Set ℕ, A ⊆ range f ∧ ∀ i, Thin C (f i) := by
    rcases A.eq_empty_or_nonempty with e | h
    · exact ⟨fun _ => ∅,e ▸ empty_subset _,fun _ _ _ hx => hx.1.elim⟩
    obtain ⟨f,hf⟩ := hc.exists_eq_range h
    exact ⟨f,hf.le,fun i => ht _ (hf.symm ▸ mem_range_self i)⟩
  obtain ⟨f,hf,hh⟩ := enum
  have pick (n) : ∃ y ∈ C.block n, ∀ i < n, y ∉ f i := by
    obtain ⟨g,hg,hg'⟩ := hw n
    by_contra! he
    have h (j : Fin (n+1)) : ∃ i : Fin n, g j ∈ f i := by
      obtain ⟨i,hi,hm⟩ := he _ (hg' j)
      exact ⟨⟨i,hi⟩,hm⟩
    choose v hv using h
    obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt v (by simp)
    exact ne (hg (hh (v i) n ⟨hv i,hg' i⟩ ⟨eq.symm ▸ hv j,hg' j⟩))
  choose g hg ho using pick
  have unique {i n} (hm : g i ∈ C.block n) : i = n :=
    by_contradiction fun he => disjoint_left.mp (C.disjoint _ _ he) (hg i) hm
  refine ⟨g '' S,hs.image (fun i _ j _ he => unique (n := j) (he.symm ▸ hg j)),?_,?_,?_⟩
  · intro b hb
    obtain ⟨i,rfl⟩ := hf hb
    apply ((finite_Iic i).image g).subset
    rintro _ ⟨⟨n,_,rfl⟩,hm⟩
    exact mem_image_of_mem _ (show n ∈ Iic i from le_of_not_gt fun hn => ho n i hn hm)
  · rintro n _ ⟨⟨i,_,rfl⟩,hi⟩ _ ⟨⟨j,_,rfl⟩,hj⟩
    exact congrArg g ((unique hi).trans (unique hj).symm)
  ext n
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,he⟩
    exact unique he ▸ hi
  exact fun hn => ⟨_,mem_image_of_mem _ hn,hg n⟩

/-- Pruning a single orthogonal set without losing any countably
many infinite intersections. -/
theorem thin_sample (C : FinSequence ℕ) (f : ℕ → Set ℕ)
    (hf : ∀ i, (f i ∩ a).Infinite) :
    ∃ b ⊆ a, Thin C b ∧ ∀ i, (f i ∩ b).Infinite := by
  classical
  let block (x : ℕ) := {x} ∪ ⋃ n ∈ {n | x ∈ C.block n}, C.block n
  have finite (x) : (block x).Finite := by
    have sub : {n | x ∈ C.block n}.Subsingleton := by
      intro i hi j hj
      exact by_contradiction fun he => disjoint_left.mp (C.disjoint _ _ he) hi hj
    exact (finite_singleton _).union (sub.finite.biUnion fun n _ => C.finite n)
  have pick (n : ℕ) (v : Iio n → ℕ) :
      ∃ y ∈ f (Nat.unpair n).1 ∩ a, y ∉ ⋃ x ∈ range v, block x := by
    haveI : Finite (Iio n) := (finite_Iio n).to_subtype
    exact (hf _).exists_notMem_finite ((finite_range v).biUnion fun x _ => finite x)
  let g : ℕ → ℕ := wellFounded_lt.fix fun i v =>
    (pick i (fun j => v j.val j.property)).choose
  have step (n) : g n ∈ f (Nat.unpair n).1 ∩ a ∧ ∀ i < n, g n ∉ block (g i) := by
    have he : g n = (pick n (fun j => g j.val)).choose := WellFounded.fix_eq _ _ _
    have h := (pick n (fun j => g j.val)).choose_spec
    rw [← he] at h
    exact ⟨h.1,fun i hi hx => h.2 (mem_iUnion₂.mpr ⟨_,mem_range_self ⟨i,hi⟩,hx⟩)⟩
  have inj : Function.Injective g := by
    intro i j h
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ((step j).2 i hij (Or.inl h.symm)).elim
    · rfl
    exact ((step i).2 j hji (Or.inl h)).elim
  refine ⟨range g,range_subset_iff.mpr (fun n => (step n).1.2),?_,fun i => ?_⟩
  · rintro n _ ⟨⟨i,rfl⟩,hi⟩ _ ⟨⟨j,rfl⟩,hj⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ((step j).2 i hij (Or.inr (mem_iUnion₂.mpr ⟨n,hi,hj⟩))).elim
    · rfl
    exact ((step i).2 j hji (Or.inr (mem_iUnion₂.mpr ⟨n,hj,hi⟩))).elim
  let y (k : ℕ) := g (Nat.pair i k)
  apply (infinite_range_of_injective (f := y)
    (fun _ _ h => (Nat.pair_eq_pair.mp (inj h)).2)).mono
  rintro _ ⟨k,rfl⟩
  exact ⟨by simpa only [y,Nat.unpair_pair] using (step (Nat.pair i k)).1.1,mem_range_self _⟩

theorem diagonal (hw : Wide C) (ha : ADFamily A)
    (ht : ∀ b ∈ A, Thin C b) (hc : A.Countable) (hT : T.Countable) :
    ∃ b, b.Infinite ∧ b ∈ Orthogonal A ∧ Thin C b ∧
      ∀ X ∈ T, ¬ InIdeal A X → (X ∩ b).Infinite := by
  have hu : ¬ InIdeal A univ := by
    obtain ⟨b,hi,ho,_⟩ := realize hw ht hc univ infinite_univ
    exact fun hs => hi (by simpa using orthogonal_generated_iff.mpr ho Set.univ hs)
  let U := insert (univ : Set ℕ) {x ∈ T | ¬ InIdeal A x}
  have hc' : U.Countable :=
    (hT.mono (show {x ∈ T | ¬ InIdeal A x} ⊆ T from fun _ h => h.1)).insert _
  obtain ⟨f,hf⟩ := hc'.exists_eq_range (insert_nonempty _ _)
  have pos (n) : ¬ InIdeal A (f n) := by
    have h : f n ∈ U := hf.symm ▸ mem_range_self n
    rcases h with h | h
    · exact (show f n = Set.univ from h).symm ▸ hu
    exact h.2
  obtain ⟨a,_,ho,hh⟩ := simultaneous_escape ha
    ((le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_boundingNumber) f pos
  obtain ⟨b,hb,hThin,hits⟩ := thin_sample C f hh
  refine ⟨b,((hits 0).mono inter_subset_right),fun _ h =>
    (ho _ h).subset (fun _ hx => ⟨hb hx.1,hx.2⟩),hThin,?_⟩
  intro X hX hpos
  obtain ⟨j,rfl⟩ := (show X ∈ range f by rw [← hf]; exact Or.inr ⟨hX,hpos⟩)
  exact hits j

end InfinitaryCombinatorics.MADTheory.TraceTest
