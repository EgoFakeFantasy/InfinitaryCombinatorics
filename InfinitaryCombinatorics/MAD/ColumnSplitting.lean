import InfinitaryCombinatorics.MAD.NodeEscape

/-! Mildenberger–Raghavan–Steprāns, *Splitting families and complete separability*,
Theorem 6. Distinguish splitting infinitely many rows on each side from splitting every row.
Rows need not be pairwise disjoint. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants SetIdeal

/-- The witnesses to 𝔰_{ω,ω}. The two infinite index sets may differ. -/
def ColumnSplitting (S : Set (Set ℕ)) : Prop :=
  ∀ R : ℕ → Set ℕ, (∀ n, (R n).Infinite) →
    ∃ t ∈ S, ∀ v, {n | (R n ∩ side t v).Infinite}.Infinite

theorem ColumnSplitting.splitting {S} (h : ColumnSplitting S) : R0.Splitting S := by
  intro r hr
  obtain ⟨t,ht,hs⟩ := h (fun _ => r) (fun _ => hr)
  refine ⟨t,ht,(split_sides t r).mpr fun v => ?_⟩
  obtain ⟨n,hn⟩ := (hs v).nonempty
  exact hn

theorem ColumnSplitting.bound {S} (h : ColumnSplitting S) : R0.splittingNumber ≤ #S :=
  R0.splittingNumber_le h.splitting

theorem columnSplitting_of_omega {S} (h : OmegaSplitting S) : ColumnSplitting S := by
  intro R hR
  obtain ⟨t,ht,hs⟩ := h R hR
  exact ⟨t,ht,fun v => infinite_univ.mono fun n _ => (split_sides t _).mp (hs n) v⟩

/-- Row-small sets have infinite intersection with just finitely many rows. -/
def rowIdeal (R : ℕ → Set ℕ) : SetIdeal ℕ where
  Small p := {n | (R n ∩ {x | p x}).Infinite}.Finite
  empty_small := by simp
  subset_small h hs := h.subset fun _ hi => hi.mono (inter_subset_inter_right _ (fun x => hs x))
  union_small h k := by
    apply (h.union k).subset
    intro n hn
    by_contra he
    apply hn
    apply ((not_infinite.mp (not_or.mp he).1).union (not_infinite.mp (not_or.mp he).2)).subset
    exact fun _ hx => hx.2.imp (fun hm => ⟨hx.1,hm⟩) (fun hm => ⟨hx.1,hm⟩)

/-- A common tail cutoff for fewer than 𝔟 row-small sets. Only the eventual
threshold, not the cutoff function, depends on the individual test. -/
theorem simultaneous_trim {U : Set (Set ℕ)} {R : ℕ → Set ℕ}
    (hc : #U < boundingNumber) (hh : ∀ t ∈ U, (rowIdeal R).Small (· ∈ t)) :
    ∃ g : ℕ → ℕ, ∀ t ∈ U, ∃ N, ∀ n ≥ N, ∀ x ∈ R n ∩ t, x ≤ g n := by
  classical
  have cut (t : U) (n : ℕ) : ∃ m, (R n ∩ t.val).Finite →
      ∀ x ∈ R n ∩ t.val, x ≤ m := by
    by_cases he : (R n ∩ t.val).Finite
    · obtain ⟨m,hm⟩ := he.bddAbove
      exact ⟨m,fun _ _ hx => hm hx⟩
    exact ⟨0,fun h' => (he h').elim⟩
  choose d hd using cut
  obtain ⟨g,hg⟩ := bounding_of_card_lt hc d
  refine ⟨g,fun t ht => ?_⟩
  let u : U := ⟨t,ht⟩
  obtain ⟨N,hN⟩ := hg u
  obtain ⟨m,hm⟩ := (show {n | (R n ∩ t).Infinite}.Finite from hh t ht).bddAbove
  refine ⟨max N (m+1),fun n hn x hx => ?_⟩
  have hf : (R n ∩ t).Finite := not_infinite.mp fun he =>
    (not_lt_of_ge (hm he)) (lt_of_lt_of_le (Nat.lt_succ_self m) (max_le_iff.mp hn).2)
  exact (hd u n hf x hx).trans (hN n (max_le_iff.mp hn).1)

theorem columnSplitting_of_small {S} (h : R0.Splitting S) (hc : #S < boundingNumber) :
    ColumnSplitting S := by
  classical
  intro R hR
  by_contra hn
  have bad (t : S) : ∃ v, (rowIdeal R).Small (· ∈ side t.val v) := by
    by_contra! he
    exact hn ⟨_,t.property,he⟩
  choose v hv using bad
  let Y (t : S) := side t.val (v t)
  obtain ⟨g,hg⟩ := simultaneous_trim (R := R) (U := range Y) (mk_range_le.trans_lt hc)
    (by rintro _ ⟨t,rfl⟩; exact hv t)
  choose x hx hl using fun n => infinite_tail_point (hR n) (g n+n+1)
  have inf : (range x).Infinite := by
    intro hf
    obtain ⟨n,hb⟩ := hf.bddAbove
    have := hb (mem_range_self n)
    have := hl n
    omega
  obtain ⟨t,ht,he⟩ := h _ inf
  let u : S := ⟨t,ht⟩
  obtain ⟨N,hN⟩ := hg _ (mem_range_self u)
  apply (split_sides _ _).mp he (v u)
  apply ((finite_lt_nat N).image x).subset
  rintro _ ⟨⟨n,rfl⟩,hxn⟩
  refine ⟨n,show n < N from lt_of_not_ge fun hn' => ?_,rfl⟩
  have h1 := hN n hn' _ ⟨hx n,hxn⟩
  have h2 := hl n
  omega

/-- A single sequence of length 𝔰 works for both kinds of positive refinement. -/
theorem joint_splitters : ∃ X : SIndex → Set ℕ,
    PositiveSplitters (range X) ∧ ColumnSplitting (range X) := by
  classical
  have ex : ∃ S, (PositiveSplitters S ∧ ColumnSplitting S) ∧ #S = R0.splittingNumber := by
    rcases lt_or_ge R0.splittingNumber boundingNumber with h | h
    · obtain ⟨S,hs,he⟩ := R0.exists_minimal_splitting
      exact ⟨S,⟨positive_of_small hs (he.trans_lt h),columnSplitting_of_small hs
        (he.trans_lt h)⟩,he⟩
    obtain ⟨S,hs,he⟩ := exists_minimum_omegaSplitting
    exact ⟨S,⟨positive_of_omega hs,columnSplitting_of_omega hs⟩,he.trans (le_antisymm
      (omegaSplitting_le_max.trans (max_le h le_rfl)) splittingNumber_le_omegaSplittingNumber)⟩
  obtain ⟨S,hs,he⟩ := ex
  have eq : #SIndex = #S := (mk_ord_toType _).trans he.symm
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  refine ⟨fun i => (e i).val,?_⟩
  rwa [show range (fun i => (e i).val) = S by
    ext t
    constructor
    · rintro ⟨i,rfl⟩; exact (e i).property
    · intro h
      obtain ⟨i,hi⟩ := e.surjective ⟨t,h⟩
      exact ⟨i,congrArg Subtype.val hi⟩]

theorem exists_minimum_columnSplitting : ∃ S, ColumnSplitting S ∧ #S = R0.splittingNumber := by
  obtain ⟨X,_,hx⟩ := joint_splitters
  exact ⟨_,hx,le_antisymm (mk_range_le.trans (mk_ord_toType _).le) hx.bound⟩

theorem ColumnSplitting.refine {S} (h : ColumnSplitting S) (R : ℕ → Set ℕ) (u : Set ℕ)
    (hu : Positive (rowIdeal R) u) :
    ∃ t ∈ S, ∀ v, Positive (rowIdeal R) (u ∩ side t v) := by
  let J := {n | (R n ∩ u).Infinite}
  let e := (show J.Infinite from hu).natEmbedding J
  let k (n : ℕ) := (e n).val
  have hk : Function.Injective k := Subtype.val_injective.comp e.injective
  obtain ⟨t,ht,hs⟩ := h (fun n => R (k n) ∩ u) (fun n => (e n).property)
  refine ⟨t,ht,fun v => ?_⟩
  apply ((hs v).image hk.injOn).mono
  rintro _ ⟨n,hn,rfl⟩
  apply hn.mono
  exact fun _ hx => ⟨hx.1.1,hx.1.2,hx.2⟩

end InfinitaryCombinatorics.MADTheory
