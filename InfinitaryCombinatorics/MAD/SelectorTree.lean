import InfinitaryCombinatorics.MAD.FinIntersection
import InfinitaryCombinatorics.MAD.VietorisTrace

/-!
# Selectors indexed by finitely supported binary strings

The finite set of positions carrying a one is unchanged by a zero
extension. Each level has a common block and distinct selected points.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Topology

structure SelectorTree (C : FinSequence ℕ) (A : Set (Set ℕ)) where
  n : ℕ → ℕ
  mono : StrictMono n
  c : Finset ℕ → Set ℕ
  old : ∀ s, c s ∈ A
  inj : Function.Injective c
  y : ℕ → Finset ℕ → ℕ
  hit : ∀ k s, s ⊆ Finset.range k → y k s ∈ c s ∩ C.block (n k)
  sep : ∀ k s t, s ⊆ Finset.range k → t ⊆ Finset.range k → y k s = y k t → s = t

namespace SelectorTree

variable {C : FinSequence ℕ} {A : Set (Set ℕ)} (T : SelectorTree C A)

def ones (x : ℕ → Bool) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun i => x i = true

theorem mem_ones {x : ℕ → Bool} {k i : ℕ} : i ∈ ones x k ↔ i < k ∧ x i = true := by
  rw [ones,Finset.mem_filter,Finset.mem_range]

theorem ones_subset (x : ℕ → Bool) (k : ℕ) : ones x k ⊆ Finset.range k :=
  Finset.filter_subset _ _

def select (x : ℕ → Bool) (k : ℕ) : ℕ := T.y k (ones x k)

/-- Only count the points actually used at each level. -/
def points (k : ℕ) : Set ℕ := T.y k '' (↑(Finset.range k).powerset : Set (Finset ℕ))

theorem points_subset (k : ℕ) : T.points k ⊆ C.block (T.n k) := by
  rintro _ ⟨s,h,rfl⟩
  exact (T.hit k s (Finset.mem_powerset.mp h)).2

theorem select_mem (x : ℕ → Bool) (k : ℕ) : T.select x k ∈ T.points k :=
  ⟨ones x k,Finset.mem_powerset.mpr (ones_subset x k),rfl⟩

theorem select_center (x : ℕ → Bool) (k : ℕ) : T.select x k ∈ T.c (ones x k) :=
  (T.hit k _ (ones_subset x k)).1

theorem select_block (x : ℕ → Bool) (k : ℕ) : T.select x k ∈ C.block (T.n k) :=
  T.points_subset k (T.select_mem x k)

theorem continuous_select : Continuous T.select := by
  refine continuous_pi fun k => continuous_iff_continuousAt.mpr fun x => ?_
  apply Filter.EventuallyEq.continuousAt (y := T.select x k)
  have h : ∀ᶠ z in 𝓝 x, ∀ i ∈ (↑(Finset.range k) : Set ℕ), z i = x i :=
    (Finset.range k).finite_toSet.eventually_all.mpr fun i _ =>
      (continuous_apply i).continuousAt ((isOpen_discrete {x i}).mem_nhds (mem_singleton _))
  refine h.mono fun z hz => congrArg (T.y k) ?_
  ext i
  rw [mem_ones,mem_ones]
  exact and_congr_right fun hi => by rw [hz i (Finset.mem_range.mpr hi)]

theorem eventually_ne {x z : ℕ → Bool} (ne : x ≠ z) :
    ∀ᶠ k in atTop, T.select x k ≠ T.select z k := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  filter_upwards [eventually_gt_atTop i] with k hk
  intro eq
  have he := T.sep k _ _ (ones_subset x k) (ones_subset z k) eq
  apply hi
  apply Bool.eq_iff_iff.mpr
  simpa only [mem_ones,hk,true_and] using
    (show i ∈ ones x k ↔ i ∈ ones z k by rw [he])

/-- The center eventually leaves any fixed member along an infinite input. -/
theorem eventually_center_ne {x : ℕ → Bool} (inf : {i | x i = true}.Infinite) (b : Set ℕ) :
    ∀ᶠ k in atTop, T.c (ones x k) ≠ b := by
  by_cases hb : b ∈ range T.c
  · obtain ⟨s,rfl⟩ := hb
    obtain ⟨i,hi,out⟩ := inf.exists_notMem_finset s
    filter_upwards [eventually_gt_atTop i] with k hk
    intro eq
    apply out
    rw [← T.inj eq]
    exact mem_ones.mpr ⟨hk,hi⟩
  exact Eventually.of_forall fun k eq => hb ⟨ones x k,eq⟩

/-- Separation at a fixed depth holds uniformly over its finitely many centers. -/
theorem depth_bound {B : Set (Set ℕ)} (inc : A ⊆ B) (ha : ADFamily B)
    {b : Set ℕ} (hb : b ∈ B) (j : ℕ) :
    ∃ N, ∀ k ≥ N, ∀ s ⊆ Finset.range j,
      T.c s ≠ b → Disjoint (C.block (T.n k)) (T.c s ∩ b) := by
  apply eventually_atTop.1
  have ev : ∀ᶠ k in atTop, ∀ s ∈ (↑(Finset.range j).powerset : Set (Finset ℕ)),
      T.c s ≠ b → Disjoint (C.block (T.n k)) (T.c s ∩ b) := by
    refine (Finset.range j).powerset.finite_toSet.eventually_all.mpr fun s _ => ?_
    by_cases eq : T.c s = b
    · exact Eventually.of_forall fun _ ne => (ne eq).elim
    exact (T.mono.tendsto_atTop.eventually
      (TBE.PsiSpace.blocks_avoid C (ha.2 _ (inc (T.old s)) b hb eq))).mono fun _ h _ => h
  exact ev.mono fun _ h s hs => h s (Finset.mem_powerset.mpr hs)

end SelectorTree
end InfinitaryCombinatorics.MADTheory
