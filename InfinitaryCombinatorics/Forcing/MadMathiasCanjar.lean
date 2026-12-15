import InfinitaryCombinatorics.Forcing.MadMathiasPreservation

/-!
# Canjar's property and domination in the Mathias completion

Chodounský–Repovš–Zdomskyy, arXiv:1401.2283, Theorem 1.1.
Use the same reading and first-endpoint names as in the Hurewicz
test. The weaker selection suffices for infinitely many small
readings, not for cofinally many readings on each prescribed subsequence.
-/

namespace InfinitaryCombinatorics.Forcing.MadMathias
open Set SetIdeal Invariants

variable {A : Set (Set ℕ)} {v : ℕ → ℕ → Completion (Poset A univ)}

/-- Even below a nonzero Boolean condition no function name is
eventually above every ground function. -/
def NoDominating (A : Set (Set ℕ)) : Prop :=
  ∀ v : ℕ → ℕ → Completion (Poset A univ), PartitionName v →
    (⨅ x, leStar (checkName _ x) v) = ⊥

theorem later_block {Y : ℕ → Set (Set ℕ)}
    (hf : ∀ n, (Y n).Finite) (hu : FinPositive (generatedIdeal A) (⋃ n, Y n))
    {b : Set ℕ} (hb : InIdeal A b) (k : ℕ) :
    ∃ n ≥ k, ∃ s ∈ Y n, Disjoint s b := by
  let Z := ⋃ n ∈ Iio k, Y n
  have hz : Z.Finite := (finite_Iio k).biUnion (fun n _ => hf n)
  have fin := hz.biUnion fun s hs => (hu.1 s (by
    obtain ⟨n,_,hn⟩ := mem_iUnion₂.mp hs
    exact mem_iUnion.mpr ⟨n,hn⟩)).1
  obtain ⟨s,hs,ds⟩ := hu.2 (b ∪ ⋃ i ∈ Z, i) (hb.union (inIdeal_of_finite A fin))
  obtain ⟨i,hi⟩ := (hu.1 s hs).2
  obtain ⟨n,hn⟩ := mem_iUnion.mp hs
  refine ⟨n,le_of_not_gt fun lt => ?_,s,hn,ds.mono_right subset_union_left⟩
  exact Set.disjoint_left.mp ds hi (Or.inr (mem_iUnion₂.mpr ⟨s,
    mem_iUnion₂.mpr ⟨n,lt,hn⟩,hi⟩))

theorem stem_often (proper : ¬ InIdeal A univ)
    (h : FinCanjar (generatedIdeal A)) (hv : PartitionName v) (t : Finset ℕ) :
    ∃ g : ℕ → ℕ, ∀ p : Poset A univ, p.stem = t →
      ∀ k, ∃ n ≥ k, ∃ m ≤ g n, cone p ⊓ v n m ≠ ⊥ := by
  obtain ⟨Y,hy,hu⟩ := h _ (increments_positive proper hv t)
  choose g hg using fun n => row_bound (hy n).1 (hy n).2
  refine ⟨g,fun p hp k => ?_⟩
  obtain ⟨n,hn,read⟩ := later_block (fun i => (hy i).1) hu p.small k
  exact ⟨n,hn,hg n p hp read⟩

/-- A single ground function evades the given name below *every*
condition; this is stronger than merely saying it is not dominant. -/
theorem escape_one (proper : ¬ InIdeal A univ)
    (h : FinCanjar (generatedIdeal A)) (hv : PartitionName v) :
    ∃ x, leStar (checkName _ x) v = ⊥ := by
  choose f hf using stem_often proper h hv
  obtain ⟨g,hg⟩ := countable_functions_bounded (countable_range f)
  let x := fun n => g n + 1
  refine ⟨x,?_⟩
  rw [leStar_ground _ hv]
  refine iSup_eq_bot.mpr fun k => cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ hp
  obtain ⟨l,hl⟩ := hg _ (mem_range_self p.stem)
  obtain ⟨n,hn,m,hm,pos⟩ := hf _ p rfl (max k l)
  have est : eventualTest k x n m := event_of_compatible hv pos (hp.trans (iInf_le _ n))
  exact Nat.not_succ_le_self _ ((est (le_trans (le_max_left _ _) hn)).trans
    (hm.trans (hl n (le_trans (le_max_right _ _) hn))))

theorem no_dominating (proper : ¬ InIdeal A univ)
    (h : FinCanjar (generatedIdeal A)) : NoDominating A := by
  intro v hv
  obtain ⟨x,hx⟩ := escape_one proper h hv
  exact bot_unique ((iInf_le _ x).trans_eq hx)

/-- Failure of the selection gives one partition name dominating every
ground function with Boolean value top. -/
theorem adds_dominating (h : ¬ FinCanjar (generatedIdeal A)) :
    ∃ v : ℕ → ℕ → Completion (Poset A univ), PartitionName v ∧
      ∀ x, leStar (checkName _ x) v = ⊤ := by
  classical
  unfold FinCanjar at h
  push Not at h
  obtain ⟨X,hx,h⟩ := h
  refine ⟨blockName A X, block_partition hx, fun x => ?_⟩
  have bad := h (truncations X x) (finite_truncations X x)
  have fail : ∃ b, InIdeal A b ∧ ∀ n, ¬ firstEndpoint X b n ≤ x n := by
    by_contra! all
    refine bad ⟨?_,fun b hb => ?_⟩
    · intro s hs
      obtain ⟨n,hn⟩ := mem_iUnion.mp hs
      exact (hx n).1 s hn.1
    obtain ⟨n,hn⟩ := all b hb
    obtain ⟨s,hs,ds⟩ := hits_truncation hx hb hn
    exact ⟨s,mem_iUnion.mpr ⟨n,hs⟩,ds⟩
  obtain ⟨b,hb,lt⟩ := fail
  have bd : x ≤ firstEndpoint X b := fun n => (lt_of_not_ge (lt n)).le
  exact top_unique ((block_dominates hx hb).ge.trans (check_mono bd (block_partition hx)))

theorem NoDominating.selection (h : NoDominating A) : FinCanjar (generatedIdeal A) := by
  by_contra bad
  obtain ⟨v,hv,all⟩ := adds_dominating bad
  exact cone_pos (first A univ) (bot_unique (le_top.trans_eq
    ((iInf_eq_top.mpr all).symm.trans (h v hv))))

theorem no_dominating_iff (proper : ¬ InIdeal A univ) :
    NoDominating A ↔ MengerCodes (generatedIdeal A) :=
  ⟨fun h => (mengerCodes_iff proper).mpr h.selection,
    fun h => no_dominating proper ((mengerCodes_iff proper).mp h)⟩

end InfinitaryCombinatorics.Forcing.MadMathias
