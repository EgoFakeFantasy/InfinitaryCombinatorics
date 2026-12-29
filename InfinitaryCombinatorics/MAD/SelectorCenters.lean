import InfinitaryCombinatorics.MAD.SelectorTree
import InfinitaryCombinatorics.Invariants.Splitting

/-!
# Selecting distinct points at every common block level

Each of the finitely many centers present at a given level hits the same
infinite set of blocks. Almost disjointness makes their intersections
with a sufficiently late block pairwise disjoint.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Invariants

variable {A : Set (Set ℕ)} {C : FinSequence ℕ} {D : Set ℕ}

theorem selector_tree_of_common (ha : ADFamily A) (inf : D.Infinite)
    (c : Finset ℕ → Set ℕ) (old : ∀ s, c s ∈ A) (one : Function.Injective c)
    (hit : ∀ s, D ⊆ R0.trace C (c s)) :
    ∃ T : SelectorTree C A, T.c = c ∧ ∀ k, T.n k ∈ D := by
  classical
  let L (k : ℕ) : Set (Finset ℕ) := ↑(Finset.range k).powerset
  let good (k : ℕ) := {n ∈ D | ∀ s ∈ L k, ∀ t ∈ L k, s ≠ t →
    Disjoint (C.block n) (c s ∩ c t)}
  have many (k) : (good k).Infinite := by
    have few : (L k).Finite := (Finset.range k).powerset.finite_toSet
    have late : ∀ᶠ n in atTop, ∀ s ∈ L k, ∀ t ∈ L k, s ≠ t →
        Disjoint (C.block n) (c s ∩ c t) := by
      refine few.eventually_all.mpr fun s _ => few.eventually_all.mpr fun t _ => ?_
      by_cases eq : s = t
      · exact Eventually.of_forall fun _ ne => (ne eq).elim
      exact (TBE.PsiSpace.blocks_avoid C (ha.2 _ (old s) _ (old t)
        (fun e => eq (one e)))).mono fun _ h _ => h
    obtain ⟨m,hm⟩ := eventually_atTop.1 late
    apply (inf.sdiff (finite_Iio m)).mono
    exact fun n h => ⟨h.1,hm n (le_of_not_gt h.2)⟩
  let n := risingSelector good many
  have hn (k) : n k ∈ good k := risingSelector_mem good many k
  have pick (k : ℕ) (s : Finset ℕ) : ∃ y : ℕ, s ⊆ Finset.range k →
      y ∈ c s ∩ C.block (n k) := by
    obtain ⟨y,mem⟩ := hit s (hn k).1
    exact ⟨y,fun _ => mem⟩
  choose y hy using pick
  have sep (k) (s t : Finset ℕ) (hs : s ⊆ Finset.range k)
      (ht : t ⊆ Finset.range k) (eq : y k s = y k t) : s = t := by
    by_contra ne
    have dis := (hn k).2 s (Finset.mem_powerset.mpr hs) t (Finset.mem_powerset.mpr ht) ne
    exact disjoint_left.mp dis (hy k s hs).2 ⟨(hy k s hs).1,eq.symm ▸ (hy k t ht).1⟩
  exact ⟨⟨n,risingSelector_strictMono good many,c,old,one,y,hy,sep⟩,rfl,fun k => (hn k).1⟩

end InfinitaryCombinatorics.MADTheory
