import InfinitaryCombinatorics.Forcing.MadMathiasCanjar

/-!
# Ground splitting for Hurewicz Mathias forcing

The no-unsplit clause of Chodounský–Guzmán, *Indestructibility of ideals
and MAD families*, Proposition 70 (APAL 172 (2021), 102905),
in the same completion as the preservation and destruction clauses.
In fact one interval partition works for every name in a ground
family of size below the bounding number. No name is required to
be forced infinite by the top condition.
-/

namespace InfinitaryCombinatorics.Forcing.MadMathias
open Set SetIdeal Invariants Cardinal

variable {A : Set (Set ℕ)} {X : ℕ → Completion (Poset A univ)}

/-- On the infinite part, read the least member of the name at
least n. On the rest any default works; disjointization picks zero. -/
noncomputable def nextHit (X : ℕ → Completion (Poset A univ)) (n : ℕ) :=
  disjointed (fun m => (⨆ _ : n ≤ m, X m) ⊔ (infiniteValue X)ᶜ)

theorem next_partition (X : ℕ → Completion (Poset A univ)) :
    PartitionName (nextHit X) := by
  constructor
  · intro n
    rw [nextHit,iSup_disjointed,← iSup_sup]
    exact top_unique (sup_compl_eq_top.ge.trans
      (sup_le_sup (show infiniteValue X ≤ ⨆ m ≥ n, X m from iInf_le _ n) le_rfl))
  intro n a c ne
  exact (disjoint_disjointed _ ne).eq_bot

theorem possible_hit {p : Poset A univ} {n m : ℕ} (hp : cone p ≤ infiniteValue X)
    (pos : cone p ⊓ nextHit X n m ≠ ⊥) : n ≤ m ∧ cone p ⊓ X m ≠ ⊥ := by
  have h : cone p ⊓ ((⨆ _ : n ≤ m, X m) ⊔ (infiniteValue X)ᶜ) ≠ ⊥ :=
    fun e => pos (bot_unique ((inf_le_inf_left _ (disjointed_le _ m)).trans_eq e))
  have bad : cone p ⊓ (infiniteValue X)ᶜ = ⊥ :=
    bot_unique ((inf_le_inf_right _ hp).trans_eq inf_compl_eq_bot)
  have tail : cone p ⊓ (⨆ _ : n ≤ m, X m) ≠ ⊥ := fun e =>
    h ((inf_sup_left _ _ _).trans (bot_unique (sup_le e.le bad.le)))
  obtain ⟨e,he⟩ := positive_inf_join tail
  exact ⟨e,he⟩

/-- Possible hits on every sufficiently late window. The bound is
uniform over all conditions; only the cutoff can depend on p. -/
theorem hit_windows (proper : ¬ InIdeal A univ) (h : FinHurewicz (generatedIdeal A))
    (X : ℕ → Completion (Poset A univ)) :
    ∃ g : ℕ → ℕ, ∀ p : Poset A univ, cone p ≤ infiniteValue X →
      ∃ k, ∀ n ≥ k, ∃ m ∈ Icc n (g n), cone p ⊓ X m ≠ ⊥ := by
  choose f hf using stem_bound proper h (next_partition X)
  obtain ⟨g,hg⟩ := countable_functions_bounded (countable_range f)
  refine ⟨g,fun p hp => ?_⟩
  obtain ⟨l,hl⟩ := hf p.stem p rfl
  obtain ⟨r,hr⟩ := hg _ (mem_range_self p.stem)
  refine ⟨max l r, fun n hn => ?_⟩
  obtain ⟨m,hm,poss⟩ := hl n ((le_max_left _ _).trans hn)
  obtain ⟨nm,pos⟩ := possible_hit hp poss
  exact ⟨m,⟨nm,hm.trans (hr n ((le_max_right _ _).trans hn))⟩,pos⟩

/-- If late possible hits can be placed inside every sufficiently late
block then the name, when infinite, meets any old infinite subunion
infinitely often. This is a Boolean implication, not just consistency
with one condition. -/
theorem meet_blocks {f : ℕ → ℕ} (hf : StrictMono f)
    (hits : ∀ p : Poset A univ, cone p ≤ infiniteValue X →
      ∃ k, ∀ n ≥ k, ∃ m ∈ Ico (f n) (f (n+1)), cone p ⊓ X m ≠ ⊥)
    {a : Set ℕ} (ha : a.Infinite) : infiniteValue X ≤ meetValue X (blocks f a) := by
  rw [← compl_compl (meetValue X _),← finiteOn_eq,le_compl_iff_disjoint_right]
  apply disjoint_iff.mpr
  by_contra h
  obtain ⟨l,hl⟩ := positive_inf_join (v := fun l : ℕ =>
      ⨅ m ≥ l, ⨅ _ : m ∈ blocks f a, (X m)ᶜ) h
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := cone_dense.2 _ hl
  obtain ⟨k,hk⟩ := hits p (hp.trans inf_le_left)
  obtain ⟨n,hn,kn⟩ := infinite_tail_point ha (max l k)
  obtain ⟨m,hm,pos⟩ := hk n ((le_max_right _ _).trans kn)
  have lm : l ≤ m := (le_max_left _ _).trans (kn.trans ((hf.id_le n).trans hm.1))
  have hi : m ∈ blocks f a := ⟨n,hn,hm⟩
  have bad : cone p ≤ (X m)ᶜ := (hp.trans inf_le_right).trans
    ((iInf_le _ m).trans ((iInf_le _ lm).trans (iInf_le _ hi)))
  exact pos (le_compl_iff_disjoint_right.mp bad).eq_bot

/-- A single ground partition simultaneously works on fewer than
𝔟 names, for *every* old infinite choice of its blocks. -/
theorem capture_blocks (proper : ¬ InIdeal A univ) (h : FinHurewicz (generatedIdeal A))
    {ι : Type} (small : #ι < boundingNumber)
    (v : ι → ℕ → Completion (Poset A univ)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i a, Set.Infinite a →
      infiniteValue (v i) ≤ meetValue (v i) (blocks f a) := by
  choose g hg using fun i => hit_windows proper h (v i)
  obtain ⟨r,hr⟩ := Relational.bounded_small (R := EventuallyLE) (s := range g)
    (mk_range_le.trans_lt small)
  obtain ⟨f,hf,_,hf'⟩ := thin_gaps (infinite_univ : (univ : Set ℕ).Infinite) r
  refine ⟨f,hf,fun i _ ha => meet_blocks hf (fun p hp => ?_) ha⟩
  obtain ⟨k,hk⟩ := hg i p hp
  obtain ⟨l,hl⟩ := hr _ (mem_range_self i)
  refine ⟨max k l,fun n hn => ?_⟩
  have le : max k l ≤ f n := hn.trans (hf.id_le n)
  obtain ⟨m,hm,pos⟩ := hk _ ((le_max_left _ _).trans le)
  exact ⟨m,⟨hm.1,(hm.2.trans (hl _ ((le_max_right _ _).trans le))).trans_lt (hf' n)⟩,pos⟩

/-- Disjoint blocks, even if the partition starts later than zero. -/
theorem blocks_off {f : ℕ → ℕ} (hf : StrictMono f) {a : Set ℕ} :
    blocks f aᶜ ⊆ (blocks f a)ᶜ := by
  rintro m ⟨i,hi,im,mi⟩ ⟨j,hj,jm,mj⟩
  rcases lt_trichotomy i j with h|rfl|h
  · exact (not_lt_of_ge ((hf.monotone h).trans jm)) mi
  · exact hi hj
  exact (not_lt_of_ge ((hf.monotone h).trans im)) mj

theorem split_value (X : ℕ → Completion (Poset A univ)) (s : Set ℕ) :
    splits X (checkSubset _ s) = meetValue X s ⊓ meetValue X sᶜ := by
  have eq : (fun n => X n ⊓ (checkSubset _ s n)ᶜ) =
      X ⊓ checkSubset _ sᶜ := by
    funext n
    by_cases h : n ∈ s <;> simp [checkSubset,h]
  exact congrArg (fun v => meetValue X s ⊓ infiniteValue v) eq

/-- One old set simultaneously splits all the names wherever they
are infinite. Both the cut and the list of names are in the ground
model; the Boolean conditions under consideration are arbitrary. -/
theorem ground_split (proper : ¬ InIdeal A univ) (h : FinHurewicz (generatedIdeal A))
    {ι : Type} (small : #ι < boundingNumber) (v : ι → ℕ → Completion (Poset A univ)) :
    ∃ s : Set ℕ, ∀ i, infiniteValue (v i) ≤ splits (v i) (checkSubset _ s) := by
  obtain ⟨f,hf,hit⟩ := capture_blocks proper h small v
  let a := range (fun n : ℕ => 2*n)
  have ha : a.Infinite :=
    infinite_range_of_injective (by intro n m e;dsimp at e;omega)
  have hc : aᶜ.Infinite := by
    have hodd : (range (fun n : ℕ => 2*n+1)).Infinite :=
      infinite_range_of_injective (by intro n m e;dsimp at e;omega)
    refine hodd.mono ?_
    rintro _ ⟨n,rfl⟩ ⟨m,he⟩
    change 2*m = 2*n+1 at he
    omega
  refine ⟨blocks f a,fun i => ?_⟩
  rw [split_value]
  exact le_inf (hit i a ha) ((hit i aᶜ hc).trans (meetValue_mono (blocks_off hf)))

/-- No nonzero part of the completion adds an infinite subset of
the naturals unsplit by every ground set. -/
def NoUnsplit (A : Set (Set ℕ)) : Prop :=
  ∀ X : ℕ → Completion (Poset A univ),
    infiniteValue X ⊓ (⨅ s : Set ℕ, unsplitValue X s) = ⊥

theorem no_unsplit (proper : ¬ InIdeal A univ) (h : FinHurewicz (generatedIdeal A)) :
    NoUnsplit A := by
  intro X
  obtain ⟨s,hs⟩ := ground_split proper h (ι := ℕ)
    (by simpa using aleph0_lt_boundingNumber) (fun _ => X)
  have hit : infiniteValue X ≤ meetValue X s ⊓ meetValue X sᶜ := by
    simpa only [split_value] using hs 0
  have esc : infiniteValue X ≤ (unsplitValue X s)ᶜ := by
    simpa only [unsplitValue,finiteOn_eq,compl_sup,compl_compl] using hit
  exact bot_unique ((inf_le_inf esc (iInf_le _ s)).trans_eq compl_inf_eq_bot)

/-- Proposition 70, all clauses on the same generated ideal and
the same completion; destruction uses the actual generic union. -/
theorem shelah_steprans_mathias (ha : R0.AlmostDisjoint A) (h : SS A) :
    HurewiczCodes (generatedIdeal A) ∧ ChainCondition ℵ₁ (Completion (Poset A univ)) ∧
    NoUnsplit A ∧ NoDominating A ∧ AlmostBounding A ∧ PreservesUnbounded A ∧
    InfiniteName (value A univ) ∧ (⨅ a : A, finiteOn (value A univ) a.val) = ⊤ := by
  have proper := ideal_proper_of_infinite_ad ha
  have fin := h.finHurewicz ha.2
  exact ⟨(hurewiczCodes_iff proper).mpr fin,ccc A univ,no_unsplit proper fin,
    no_dominating proper fin.canjar,(ss_preserves_and_destroys ha h).2⟩

end InfinitaryCombinatorics.Forcing.MadMathias
