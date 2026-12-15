import InfinitaryCombinatorics.Filters.Points
import InfinitaryCombinatorics.Forcing.EDDestruction
import InfinitaryCombinatorics.MAD.SSHurewicz
import InfinitaryCombinatorics.Invariants.Ideal

/-!
# Sparse one-point selections in the finite-set lift

Chodounský–Guzmán–Hrušák, *Mathias–Prikry and Laver type forcing*,
Definition 18 and Theorem 19 (arXiv:1501.02400). We give a direct
combinatorial argument for the selective-to-Ramsey step of that theorem.

An element of a positive row is a **nonempty finite block** of naturals.
Selecting a point of a row means selecting one entire block. The trick is
to ask for packets of n+1 blocks at widely spaced indices. A previously
used index excludes at most one member of the packet. This is specific
to the finite-set lift: the union of a finite packet is still a block.
-/

namespace InfinitaryCombinatorics.SetIdeal

open Set

variable {J : SetIdeal ℕ}

/-- Positive selectors for the lift, not selectivity of the base filter. -/
def FinSelective (J : SetIdeal ℕ) : Prop :=
  ∀ X : ℕ → Set (Set ℕ), (∀ n, FinPositive J (X n)) →
    ∃ t : ℕ → Set ℕ, (∀ n, t n ∈ X n) ∧ FinPositive J (range t)

theorem FinSelective.canjar (hs : J.FinSelective) : J.FinCanjar := by
  intro X hX
  obtain ⟨t,ht,hp⟩ := hs X hX
  refine ⟨fun n => {t n},fun n => ⟨finite_singleton _,singleton_subset_iff.mpr (ht n)⟩,?_⟩
  rwa [iUnion_singleton_eq_range]

theorem FinPositive.late {Y : ℕ → Set ℕ} (h : J.FinPositive (range Y))
    (hj : J.Admissible) {b : Set ℕ} (hb : J.Small (· ∈ b)) (k : ℕ) :
    ∃ i > k, Disjoint (Y i) b := by
  have fin : (⋃ i ∈ Iic k, Y i).Finite :=
    (finite_Iic k).biUnion fun i _ => (h.1 _ (mem_range_self i)).1
  obtain ⟨_,⟨i,rfl⟩,hd⟩ := h.2 (b ∪ ⋃ i ∈ Iic k, Y i) (J.union_small hb (hj.finite_small fin))
  refine ⟨i,lt_of_not_ge fun l => ?_,hd.mono_right subset_union_left⟩
  obtain ⟨a,ha⟩ := (h.1 _ (mem_range_self i)).2
  exact disjoint_left.mp hd ha (.inr (mem_iUnion₂.mpr ⟨i,l,ha⟩))

namespace SparsePackets

/-- An arbitrary sequence of packets, not necessarily increasing from
one packet to the next. A single earlier choice obstructs at most one
of the current packet's n+1 candidate indices. -/
private theorem fresh {h : ℕ → ℕ} (mono : Monotone h) (n : ℕ)
    (p : Fin (n+1) → ℕ) (sp : ∀ i j, i < j → h (h (p i)) < p j) (g : ℕ → ℕ) :
    ∃ i, ∀ m < n, h (g m) < p i ∨ h (p i) < g m := by
  by_contra bad
  push Not at bad
  choose u hu h₁ h₂ using bad
  let f (i : Fin (n+1)) : Fin n := ⟨u i,hu i⟩
  have step (i j) (l : i < j) (eq : f i = f j) : False := by
    have e : u i = u j := congrArg Fin.val eq
    exact (sp i j l).not_ge ((h₁ j).trans (mono (e ▸ h₂ i)))
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact (step i j l e).elim
    · exact l
    · exact (step j i l e.symm).elim
  have e := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at e
  exact Nat.not_succ_le_self n e

theorem choose_separated {h : ℕ → ℕ} (mono : Monotone h) (up : ∀ i, i ≤ h i)
    (p : ∀ n : ℕ, Fin (n+1) → ℕ)
    (sp : ∀ n i j, i < j → h (h (p n i)) < p n j) :
    ∃ g : ℕ → ℕ, (∀ n, g n ∈ range (p n)) ∧ Function.Injective g ∧
      ∀ i ∈ range g, ∀ j ∈ range g, i < j → h i < j := by
  classical
  choose pick good using fun n g => fresh mono n (p n) (sp n) g
  let W : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun n w => Function.update w n (p n (pick n w)))
  let g (n : ℕ) := p n (pick n (W n))
  have prev (i n : ℕ) (l : i < n) : W n i = g i := by
    induction n with
    | zero => exact (Nat.not_lt_zero i l).elim
    | succ n ih =>
      change Function.update (W n) n (g n) i = g i
      rcases Nat.lt_succ_iff_lt_or_eq.mp l with lt|rfl
      · rw [Function.update_of_ne lt.ne,ih lt]
      exact Function.update_self _ _ _
  have sep (i j : ℕ) (l : i < j) : h (g i) < g j ∨ h (g j) < g i := by
    have a := good j (W j) i l
    rw [prev i j l] at a
    exact a
  have diff (i j : ℕ) (ne : i ≠ j) : h (g i) < g j ∨ h (g j) < g i :=
    (lt_or_gt_of_ne ne).elim (sep i j) (fun h => (sep j i h).symm)
  refine ⟨g,fun n => ⟨_,rfl⟩,?_,?_⟩
  · intro i j eq
    by_contra ne
    have a := diff i j ne
    rw [eq] at a
    exact (up (g j)).not_gt (a.elim id id)
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ l
  exact (diff i j (fun e => l.ne (congrArg g e))).resolve_right
    (not_lt_of_ge (l.le.trans (up _)))

/-- The unions of n+1 well separated blocks still form a positive row. -/
private theorem packets {Y : ℕ → Set ℕ} (hp : J.FinPositive (range Y))
    (hj : J.Admissible) (k : ℕ) (h : ℕ → ℕ) (up : ∀ i, i ≤ h i) (n : ℕ) :
    J.FinPositive {s | s.Finite ∧ s.Nonempty ∧ ∃ p : Fin (n+1) → ℕ,
      (∀ i, k ≤ p i) ∧ (∀ i j, i < j → h (h (p i)) < p j) ∧ ∀ i, Y (p i) ⊆ s} := by
  refine ⟨fun _ hs => ⟨hs.1,hs.2.1⟩,?_⟩
  intro b hb
  choose next big avoid using hp.late hj hb
  let g : ℕ → ℕ := Nat.rec (next k) (fun _ i => next (h (h i)))
  have step (i) : h (h (g i)) < g (i+1) := big _
  have mono : StrictMono g :=
    strictMono_nat_of_lt_succ fun i => ((up _).trans (up _)).trans_lt (step i)
  let p (i : Fin (n+1)) := g i.val
  let s := ⋃ i, Y (p i)
  have fin : s.Finite := finite_iUnion fun i => (hp.1 _ (mem_range_self _)).1
  have sub (i : Fin (n+1)) : Y (p i) ⊆ s := subset_iUnion (fun j => Y (p j)) i
  refine ⟨s,⟨fin,((hp.1 _ (mem_range_self _)).2.mono (sub 0)),p,?_,?_,sub⟩,?_⟩
  · exact fun i => (show k < g 0 from big _).le.trans (mono.monotone (Nat.zero_le i.val))
  · exact fun i j l => (step i.val).trans_le (mono.monotone l)
  · refine disjoint_left.mpr fun i hi => ?_
    obtain ⟨j,m⟩ := mem_iUnion.mp hi
    have dis (a : ℕ) : Disjoint (Y (g a)) b := by
      cases a with
      | zero => exact avoid _
      | succ a => exact avoid _
    exact disjoint_left.mp (dis j.val) m

end SparsePackets

/-- Thin a given positive sequence, while retaining positivity, with
arbitrary prescribed gaps. The conclusion is about the old blocks,
not about unions replacing those blocks. -/
theorem FinSelective.sparse (hs : J.FinSelective) (hj : J.Admissible)
    {Y : ℕ → Set ℕ} (hp : J.FinPositive (range Y)) (k : ℕ) (f : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ k ≤ g 0 ∧ (∀ i, f (g i) < g (i+1)) ∧
      J.FinPositive (range (Y ∘ g)) := by
  classical
  let h (i : ℕ) := max i ((Finset.range (i+1)).sup f)
  have up (i) : i ≤ h i := le_max_left _ _
  have dom (i) : f i ≤ h i := (Finset.le_sup
    (f := f) (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans (le_max_right _ _)
  have mono : Monotone h :=
    fun _ _ l => max_le_max l (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ l)))
  obtain ⟨s,mem,pos⟩ := hs _ (SparsePackets.packets hp hj k h up)
  choose p lo sep sub using fun n => (mem n).2.2
  obtain ⟨a,m,inj,dist⟩ := SparsePackets.choose_separated mono up p sep
  have ai : (range a).Infinite := infinite_range_of_injective inj
  let g := Nat.nth (range a).Mem
  have hr : range g = range a := Nat.range_nth_of_infinite ai
  have hm : StrictMono g := Nat.nth_strictMono ai
  have ge (i) : g i ∈ range a := by rw [← hr]; exact mem_range_self _
  refine ⟨g,hm,?_,fun i => (dom _).trans_lt
    (dist _ (ge i) _ (ge (i+1)) (hm (Nat.lt_succ_self _))),?_,?_⟩
  · obtain ⟨j,hj'⟩ := ge 0
    obtain ⟨l,hl⟩ := m j
    rw [← hj',← hl]
    exact lo _ _
  · rintro _ ⟨i,rfl⟩
    exact hp.1 _ (mem_range_self (g i))
  intro b hb
  obtain ⟨_,⟨n,rfl⟩,dis⟩ := pos.2 _ hb
  obtain ⟨j,e⟩ := m n
  have ha : a n ∈ range g := by rw [hr]; exact mem_range_self _
  obtain ⟨i,ei⟩ := ha
  refine ⟨Y (g i),mem_range_self (f := Y ∘ g) i,dis.mono_left ?_⟩
  rw [ei,← e]
  exact sub _ _

end InfinitaryCombinatorics.SetIdeal
