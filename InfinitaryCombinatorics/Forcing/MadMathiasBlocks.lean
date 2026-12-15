import InfinitaryCombinatorics.Forcing.MadMathiasReading

/-!
# One Mathias name reading an arbitrary sequence of positive block families

Each row records the first upper endpoint of a finite block added to
the stem in the prescribed tail. Simultaneously for every old ideal
member the name eventually dominates the first endpoint of a block
missing that member. This is the reverse direction needed in both
the Menger and the Hurewicz tests.
-/

namespace InfinitaryCombinatorics.Forcing.MadMathias
open Set SetIdeal Invariants

variable {A : Set (Set ℕ)} {X : ℕ → Set (Set ℕ)} {n m : ℕ} {b : Set ℕ}

theorem extend_by (p : Poset A univ) {s : Set ℕ} (hs : s.Finite) (sub : s ⊆ p.pool) :
    ∃ q ≤ p, s ⊆ (q.stem : Set ℕ) := by
  classical
  obtain ⟨q,eq,hq⟩ := normalize (t := p.stem ∪ hs.toFinset) (subset_univ _) p.small
  refine ⟨q,⟨?_,hq,?_⟩,?_⟩
  · rw [eq]
    exact Finset.subset_union_left
  · intro i hi hn
    rw [eq,Finset.mem_union,hs.mem_toFinset] at hi
    exact sub (hi.resolve_left hn)
  intro i hi
  rw [eq,Finset.mem_coe,Finset.mem_union,hs.mem_toFinset]
  exact Or.inr hi

/-- An upper endpoint for a block wholly above the row index and
disjoint from the prescribed old small set. -/
def endpoints (X : ℕ → Set (Set ℕ)) (b : Set ℕ) (n : ℕ) :=
  {m : ℕ | ∃ s ∈ X n, s ⊆ Icc n m ∧ Disjoint s b}

theorem find_block (hx : ∀ i, FinPositive (generatedIdeal A) (X i))
    (hb : InIdeal A b) (n : ℕ) : (endpoints X b n).Nonempty := by
  obtain ⟨s,hs,ds⟩ := (hx n).2 (b ∪ Iio n) (hb.union (inIdeal_of_finite _ (finite_Iio n)))
  obtain ⟨m,hm⟩ := ((hx n).1 s hs).1.bddAbove
  exact ⟨m,s,hs,fun _ h => ⟨le_of_not_gt fun e =>
    Set.disjoint_left.mp ds h (Or.inr e),hm h⟩,ds.mono_right subset_union_left⟩

noncomputable def firstEndpoint (X : ℕ → Set (Set ℕ)) (b : Set ℕ) (n : ℕ) :=
  sInf (endpoints X b n)

theorem firstEndpoint_spec (hx : ∀ i, FinPositive (generatedIdeal A) (X i))
    (hb : InIdeal A b) (n : ℕ) :
    ∃ s ∈ X n, s ⊆ Icc n (firstEndpoint X b n) ∧ Disjoint s b :=
  Nat.sInf_mem (find_block hx hb n)

/-- Truth of reading a block by this endpoint, before disjointization. -/
noncomputable def blockValue (A : Set (Set ℕ)) (X : ℕ → Set (Set ℕ)) (n m : ℕ) :
    Completion (Poset A univ) :=
  ⨆ p : Poset A univ, ⨆ _ : ∃ s ∈ X n, s ⊆ Icc n m ∧ s ⊆ (p.stem : Set ℕ), cone p

noncomputable def blockName (A : Set (Set ℕ)) (X : ℕ → Set (Set ℕ)) (n : ℕ) :=
  disjointed (blockValue A X n)

theorem block_partition (hx : ∀ i, FinPositive (generatedIdeal A) (X i)) :
    PartitionName (blockName A X) := by
  constructor
  · intro n
    rw [blockName,iSup_disjointed]
    apply top_unique
    apply Heyting.Regular.coe_le_coe.mp
    refine fun p _ => cone_le.mp (cone_le_iSup_iff.mpr fun q _ => ?_)
    obtain ⟨m,s,hs,sb,ds⟩ := find_block hx q.small n
    have sub : s ⊆ q.pool :=
      fun i hi => by_contra fun hn => Set.disjoint_left.mp ds hi ⟨mem_univ _,hn⟩
    obtain ⟨r,hr,sr⟩ := extend_by q ((hx n).1 s hs).1 sub
    exact ⟨r,hr,m,le_iSup_of_le r (le_iSup_of_le
      (show ∃ t ∈ X n, t ⊆ Icc n m ∧ t ⊆ (r.stem : Set ℕ) from ⟨s,hs,sb,sr⟩) le_rfl)⟩
  intro n a c h
  exact (disjoint_disjointed (blockValue A X n) h).eq_bot

theorem firstEndpoint_le {p : Poset A univ} (ds : Disjoint p.pool b)
    (late : ∀ i ∈ p.stem, i < n)
    (pos : cone p ⊓ blockName A X n m ≠ ⊥) : firstEndpoint X b n ≤ m := by
  have pos' : cone p ⊓ blockValue A X n m ≠ ⊥ :=
    fun e => pos (bot_unique ((inf_le_inf_left _ (disjointed_le (blockValue A X n) m)).trans_eq e))
  unfold blockValue at pos'
  obtain ⟨q,hq⟩ := positive_inf_join pos'
  obtain ⟨⟨s,hs,sub,hstem⟩,hm⟩ := positive_inf_join hq
  obtain ⟨r,hr,rq⟩ := cone_compat.mp hm
  apply Nat.sInf_le
  refine ⟨s,hs,sub,Set.disjoint_left.mpr (fun i hi => ?_)⟩
  exact Set.disjoint_left.mp ds (hr.2.2 i (rq.1 (hstem hi))
    (fun h => (not_lt_of_ge (sub hi).1) (late i h)))

private theorem le_event {B : Type} [CompleteBooleanAlgebra B] {w : ℕ → ℕ → B}
    (hw : PartitionName w) {p : B} {T : ℕ → Prop}
    (ok : ∀ a, p ⊓ w n a ≠ ⊥ → T a) : p ≤ event (w n) T := by
  calc
    p = p ⊓ (⨆ a, w n a) := by rw [hw.1,inf_top_eq]
    _ ≤ _ := by
      rw [inf_iSup_eq]
      refine iSup_le fun a => ?_
      by_cases h : p ⊓ w n a = ⊥
      · exact h.le.trans bot_le
      exact le_iSup_of_le a (le_iSup_of_le (ok a h) inf_le_right)

/-- No condition is fixed in advance: the comparison has Boolean value
top, for the same name and every old small set. -/
theorem block_dominates (hx : ∀ i, FinPositive (generatedIdeal A) (X i))
    (hb : InIdeal A b) :
    leStar (checkName _ (firstEndpoint X b)) (blockName A X) = ⊤ := by
  rw [leStar_ground _ (block_partition hx)]
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  refine fun p _ => cone_le.mp (cone_le_iSup_iff.mpr fun q _ => ?_)
  obtain ⟨r,hr,_,ds⟩ := avoid (s := b) q (hb.mono inter_subset_right)
  obtain ⟨k,hk⟩ := r.stem.finite_toSet.bddAbove
  refine ⟨r,hr,k+1,le_iInf fun n => le_event (block_partition hx) fun m pos hn => ?_⟩
  exact firstEndpoint_le ds (fun i hi => lt_of_le_of_lt (hk hi) hn) pos

/-- Truncations used when a ground bound on the endpoints is available. -/
def truncations (X : ℕ → Set (Set ℕ)) (g : ℕ → ℕ) (n : ℕ) :=
  {s ∈ X n | s ⊆ Iic (g n)}

theorem finite_truncations (X : ℕ → Set (Set ℕ)) (g : ℕ → ℕ) (n : ℕ) :
    (truncations X g n).Finite ∧ truncations X g n ⊆ X n :=
  ⟨(finite_Iic _).finite_subsets.subset (fun _ h => h.2),fun _ h => h.1⟩

theorem hits_truncation (hx : ∀ i, FinPositive (generatedIdeal A) (X i))
    (hb : InIdeal A b) {g : ℕ → ℕ} (h : firstEndpoint X b n ≤ g n) :
    ∃ s ∈ truncations X g n, Disjoint s b := by
  obtain ⟨s,hs,sub,ds⟩ := firstEndpoint_spec hx hb n
  exact ⟨s,⟨hs,fun _ hi => (sub hi).2.trans h⟩,ds⟩

end InfinitaryCombinatorics.Forcing.MadMathias
