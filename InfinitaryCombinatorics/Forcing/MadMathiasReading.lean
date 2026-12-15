import InfinitaryCombinatorics.Forcing.MadMathiasImage
import InfinitaryCombinatorics.Forcing.GroundValues
import InfinitaryCombinatorics.MAD.IdealCovers

/-!
# Reading names from finite extensions of a Mathias stem

The finite selections from the generated ideal bound possible ground
functions below one name. The choice below a stem is uniform over all
its co-small reservoirs. Compare Chodounský–Repovš–Zdomskyy,
arXiv:1401.2283, §4, in the dual ideal convention.
-/

namespace InfinitaryCombinatorics.Forcing.MadMathias
open Set SetIdeal Invariants Cardinal

variable {A : Set (Set ℕ)} {v : ℕ → ℕ → Completion (Poset A univ)}

/-- A single coordinate can be decided by a stronger actual condition. -/
theorem read_at (hv : PartitionName v) (p : Poset A univ) (n : ℕ) :
    ∃ q ≤ p, ∃ m, cone q ≤ v n m := by
  obtain ⟨m,hm⟩ := hv.possible (cone_pos p) n
  obtain ⟨_,⟨q,rfl⟩,hq⟩ := cone_dense.2 _ hm
  obtain ⟨r,hr,hp⟩ := (cone_compat (p := q) (q := p)).mp
    (fun e => cone_pos q (bot_unique
      ((le_inf le_rfl (hq.trans inf_le_left)).trans_eq e)))
  exact ⟨r,hp,m,(cone_mono hr).trans (hq.trans inf_le_right)⟩

/-- Finite nonempty increments witnessing decisions, indexed by old stem. -/
def increments (v : ℕ → ℕ → Completion (Poset A univ)) (t : Finset ℕ) (n : ℕ) :
    Set (Set ℕ) :=
  {s | s.Nonempty ∧ ∃ q : Poset A univ, t ⊆ q.stem ∧
    s = (q.stem : Set ℕ) \ (t : Set ℕ) ∧ ∃ m, cone q ≤ v n m}

theorem increments_positive (proper : ¬ InIdeal A univ)
    (hv : PartitionName v) (t : Finset ℕ) (n : ℕ) :
    FinPositive (generatedIdeal A) (increments v t n) := by
  constructor
  · rintro s ⟨hs,q,_,rfl,_⟩
    exact ⟨q.stem.finite_toSet.diff,hs⟩
  intro b hb
  obtain ⟨p,ep,hp⟩ := normalize (A := A) (u := univ) (v := bᶜ) (t := t) (subset_univ _)
    (by simpa using (show InIdeal A b from hb))
  obtain ⟨i,hi⟩ : p.pool.Nonempty := by
    by_contra h
    exact proper (by simpa [not_nonempty_iff_eq_empty.mp h] using p.small)
  obtain ⟨r,hr,hri⟩ := take_point hi
  obtain ⟨q,hq,m,hm⟩ := read_at hv r n
  have hqp : q ≤ p := hq.trans hr
  rw [← ep]
  refine ⟨(q.stem : Set ℕ) \ (p.stem : Set ℕ),⟨⟨i,hq.1 hri,fun he => (lt_irrefl _) (p.later _ he _ hi)⟩,
    q,hqp.1,rfl,m,hm⟩,Set.disjoint_left.mpr ?_⟩
  exact fun j hj => hp (hqp.2.2 _ hj.1 hj.2)

/-- Shrinking a reservoir after a decision leaves that decision intact. -/
theorem compatible_increment {p q : Poset A univ} (sub : p.stem ⊆ q.stem)
    (ok : Disjoint ((q.stem : Set ℕ) \ (p.stem : Set ℕ)) (univ \ p.pool)) :
    Compatible q p := by
  obtain ⟨r,hr,eq,dis⟩ := avoid (s := univ \ p.pool) q (p.small.mono inter_subset_right)
  refine ⟨r,hr,sub.trans eq.ge,fun j hj => ?_,fun j hj hn => ?_⟩
  · exact by_contra fun h => Set.disjoint_left.mp dis hj ⟨mem_univ _,h⟩
  exact by_contra fun h => Set.disjoint_left.mp ok ⟨eq.le hj,hn⟩ ⟨mem_univ _,h⟩

/-- One finite selection supplies a bound valid below any old reservoir
whose complement misses at least one of the selected increments. -/
theorem row_bound {t : Finset ℕ} {n : ℕ} {Y : Set (Set ℕ)}
    (hf : Y.Finite) (sub : Y ⊆ increments v t n) :
    ∃ g : ℕ, ∀ p : Poset A univ, p.stem = t →
      (∃ s ∈ Y, Disjoint s (univ \ p.pool)) → ∃ m ≤ g, cone p ⊓ v n m ≠ ⊥ := by
  classical
  have cho : ∀ s ∈ Y, ∃ m, ∃ q : Poset A univ,
      t ⊆ q.stem ∧ s = (q.stem : Set ℕ) \ (t : Set ℕ) ∧ cone q ≤ v n m := by
    intro s hs
    obtain ⟨_,q,hq,e,m,hm⟩ := sub hs
    exact ⟨m,q,hq,e,hm⟩
  choose! f h using cho
  obtain ⟨k,hk⟩ := (hf.image f).bddAbove
  refine ⟨k,?_⟩
  rintro p rfl ⟨s,hs,ds⟩
  obtain ⟨q,hq,e,hm⟩ := h s hs
  obtain ⟨r,hr,hp⟩ := compatible_increment hq (e ▸ ds)
  exact ⟨f s,hk ⟨s,hs,rfl⟩,fun eq => cone_pos r
    (bot_unique ((le_inf (cone_mono hp) ((cone_mono hr).trans hm)).trans_eq eq))⟩

/-- Hurewicz selection provides eventual small readings below every
condition with this stem, with threshold allowed to depend on the pool. -/
theorem stem_bound (proper : ¬ InIdeal A univ)
    (h : FinHurewicz (generatedIdeal A)) (hv : PartitionName v) (t : Finset ℕ) :
    ∃ g : ℕ → ℕ, ∀ p : Poset A univ, p.stem = t →
      ∃ k, ∀ n ≥ k, ∃ m ≤ g n, cone p ⊓ v n m ≠ ⊥ := by
  obtain ⟨Y,hy,havoid⟩ := finHurewicz_iff.mp h _ (increments_positive proper hv t)
  choose g hg using fun n => row_bound (hy n).1 (hy n).2
  refine ⟨g,fun p hp => ?_⟩
  obtain ⟨k,hk⟩ := havoid (univ \ p.pool) p.small
  exact ⟨k,fun n hn => hg n p hp (hk n hn)⟩

/-- The same ground function works for every possible old lower bound,
even when different conditions witness the different comparisons. -/
theorem ground_bound (proper : ¬ InIdeal A univ)
    (h : FinHurewicz (generatedIdeal A)) (hv : PartitionName v) :
    ∃ g, ∀ x, leStar (checkName _ x) v ≠ ⊥ → EventuallyLE x g := by
  choose f hf using stem_bound proper h hv
  obtain ⟨g,hg⟩ := countable_functions_bounded (countable_range f)
  refine ⟨g,fun x hx => ?_⟩
  rw [leStar_ground x hv] at hx
  obtain ⟨k,hk⟩ := positive_join hx
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := cone_dense.2 _ hk
  obtain ⟨l,hl⟩ := hf _ p rfl
  apply EventuallyLE.trans _ (hg _ (mem_range_self p.stem))
  refine ⟨max k l,fun n hn => ?_⟩
  obtain ⟨m,hm,poss⟩ := hl n (le_trans (le_max_right _ _) hn)
  have est : eventualTest k x n m := event_of_compatible hv poss (hp.trans (iInf_le _ n))
  exact (est (le_trans (le_max_left _ _) hn)).trans hm

end InfinitaryCombinatorics.Forcing.MadMathias
