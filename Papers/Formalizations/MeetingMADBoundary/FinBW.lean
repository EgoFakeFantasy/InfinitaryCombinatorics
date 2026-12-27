import Formalizations.MeetingMADBoundary.Completed

namespace Formalizations.MeetingMADBoundary
open Set Cardinal InfinitaryCombinatorics InfinitaryCombinatorics.Invariants
open InfinitaryCombinatorics.SetIdeal InfinitaryCombinatorics.Forcing

/-- Ordinary convergence of Cantor-coded values on a set of indices. -/
def CantorConvergesOn (c : ℕ → Sacks.Space) (R : Set ℕ) (x : Sacks.Space) : Prop :=
  ∀ k, AlmostSubset R {n | PiNat.res (c n) k = PiNat.res x k}

/-- Cantor form of hereditary FinBW. The positive restriction Q is
quantified over, and convergence is ordinary, not convergence mod J. -/
def HereditaryCantorFinBW (J : SetIdeal ℕ) : Prop :=
  ∀ Q : Set ℕ, Positive J Q → ∀ c : ℕ → Sacks.Space,
    ∃ R ⊆ Q, Positive J R ∧ ∃ x, CantorConvergesOn c R x

/-- The physical finite ordinary split cells. This does not assert any
weighted extraction, only literal nesting and disjoint siblings. -/
structure BinaryCells where
  held : List Bool → Set ℕ
  infinite : ∀ s, (held s).Infinite
  child_subset : ∀ b s, held (b :: s) ⊆ held s
  sibling_disjoint : ∀ s, Disjoint (held (false :: s)) (held (true :: s))

namespace BinaryCells

theorem level_disjoint (C : BinaryCells) {s t : List Bool}
    (hlen : s.length = t.length) (hne : s ≠ t) : Disjoint (C.held s) (C.held t) := by
  induction s generalizing t with
  | nil =>
    have he : t = [] := List.length_eq_zero_iff.mp hlen.symm
    exact (hne he.symm).elim
  | cons b s ih =>
    cases t with
    | nil => simp at hlen
    | cons d t =>
      by_cases he : s = t
      · subst t
        have hbd : b ≠ d := fun h => hne (h ▸ rfl)
        cases b <;> cases d
        · exact (hbd rfl).elim
        · exact C.sibling_disjoint _
        · exact (C.sibling_disjoint _).symm
        · exact (hbd rfl).elim
      · exact (ih (by simpa using hlen) he).mono (C.child_subset _ _) (C.child_subset _ _)

theorem branch_subset (C : BinaryCells) (x : Sacks.Space) {m n : ℕ} (h : m ≤ n) :
    C.held (PiNat.res x n) ⊆ C.held (PiNat.res x m) := by
  induction n, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n hn ih =>
    rw [PiNat.res_succ]
    exact (C.child_subset _ _).trans ih

/-- Adversarial injection: the n-th source point is put in the physical
ordinary cell of its own n-bit Cantor code. -/
theorem adversarial_injection (C : BinaryCells) (c : ℕ → Sacks.Space) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ n, f n ∈ C.held (PiNat.res (c n) n) := by
  classical
  have next (n l : ℕ) : ∃ k ∈ C.held (PiNat.res (c n) n), l < k := by
    obtain ⟨k,hk,hge⟩ := infinite_tail_point (C.infinite _) (l+1)
    exact ⟨k,hk,by omega⟩
  choose q hq hge using next
  let a : ℕ → ℕ := Nat.rec (q 0 0) (fun n v => q (n+1) v)
  have ha (n : ℕ) : a n ∈ C.held (PiNat.res (c n) n) := by cases n <;> exact hq _ _
  have hs : StrictMono a := strictMono_nat_of_lt_succ (fun n => hge _ _)
  exact ⟨a,hs.injective,ha⟩

theorem finite_level_agreement (C : BinaryCells) {c : ℕ → Sacks.Space}
    {f : ℕ → ℕ} (hf : ∀ n, f n ∈ C.held (PiNat.res (c n) n))
    (x : Sacks.Space) {k n : ℕ} (hkn : k ≤ n) :
    f n ∈ C.held (PiNat.res x k) ↔ PiNat.res (c n) k = PiNat.res x k := by
  have hmem := C.branch_subset (c n) hkn (hf n)
  constructor
  · intro h
    by_contra hn
    have hd := C.level_disjoint (by simp only [PiNat.res_length]) hn
    exact Set.disjoint_left.mp hd hmem h
  · intro h
    rw [← h]
    exact hmem

/-- The pulled-back cell and the Cantor cylinder are literally equal off
the finite initial segment. This is the key fixed-source identity. -/
theorem preimage_cell_modFinite (C : BinaryCells) {c : ℕ → Sacks.Space}
    {f : ℕ → ℕ} (hf : ∀ n, f n ∈ C.held (PiNat.res (c n) n))
    (Q : Set ℕ) (x : Sacks.Space) (k : ℕ) :
    AlmostSubset (Q ∩ f ⁻¹' C.held (PiNat.res x k))
      (Q ∩ {n | PiNat.res (c n) k = PiNat.res x k}) ∧
    AlmostSubset (Q ∩ {n | PiNat.res (c n) k = PiNat.res x k})
      (Q ∩ f ⁻¹' C.held (PiNat.res x k)) := by
  constructor
  · apply (finite_lt_nat k).subset
    intro n hn
    by_contra h
    exact hn.2 ⟨hn.1.1,(C.finite_level_agreement hf x (le_of_not_gt h)).1 hn.1.2⟩
  · apply (finite_lt_nat k).subset
    intro n hn
    by_contra h
    exact hn.2 ⟨hn.1.1,(C.finite_level_agreement hf x (le_of_not_gt h)).2 hn.1.2⟩

/-- A single-label follower of all actual ordinary fork choices must
give ordinary convergence of the source code. -/
theorem follower_converges (C : BinaryCells) {c : ℕ → Sacks.Space}
    {f : ℕ → ℕ} (inj : Function.Injective f) (hf : ∀ n, f n ∈ C.held (PiNat.res (c n) n))
    (R : Set ℕ) (x : Sacks.Space)
    (hfollow : ∀ k, AlmostSubset (f '' R) (C.held (PiNat.res x k))) :
    CantorConvergesOn c R x := by
  intro k
  apply ((finite_lt_nat k).union ((hfollow k).preimage inj.injOn)).subset
  intro n hn
  by_cases hk : n < k
  · exact Or.inl hk
  · exact Or.inr ⟨mem_image_of_mem f hn.1,fun h =>
      hn.2 ((C.finite_level_agreement hf x (le_of_not_gt hk)).1 h)⟩

end BinaryCells

namespace ActualForkTree
variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
  {E : Set (Set ℕ)} (T : ActualForkTree α E)

/-- Both children of an actual constant nofork segment agree on the
whole strict history before the genuine split. Otherwise their first
disagreement makes both complementary opposite traces small on the
same positive held domain. -/
theorem children_agree_before_split (s : List Bool) (t : α)
    (ht : t < T.splitAt s) :
    (T.history (false :: s)).bit t = (T.history (true :: s)).bit t := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    by_cases hs : t < (T.history s).stop
    · exact ((T.child_prefix false s).2 t hs).symm.trans ((T.child_prefix true s).2 t hs)
    · by_contra hn
      have hd := chosen_opposite T.cut (fun i hi => ih i hi (hi.trans ht)) hn
      have h0 := T.nofork_small false s t (le_of_not_gt hs) ht
      have h1 := T.nofork_small true s t (le_of_not_gt hs) ht
      apply T.positive s
      exact (h0.union h1).mono (fun z hz => by
        by_cases h : z ∈ chosen T.cut (T.history (false :: s)).bit t
        · exact Or.inr ⟨hz,fun h' => Set.disjoint_left.mp hd h h'⟩
        · exact Or.inl ⟨hz,h⟩)

theorem literal_children_disjoint (s : List Bool) :
    Disjoint (T.held (false :: s)) (T.held (true :: s)) := by
  have hd := chosen_opposite T.cut (T.children_agree_before_split s)
    (show (T.history (false :: s)).bit (T.splitAt s) ≠
      (T.history (true :: s)).bit (T.splitAt s) by rw [T.child_bit,T.child_bit]; decide)
  exact hd.mono (T.literal_split false s) (T.literal_split true s)

def binaryCells : BinaryCells where
  held := T.held
  infinite := fun s h => T.positive s (inIdeal_of_finite E h)
  child_subset := T.child_subset
  sibling_disjoint := T.literal_children_disjoint

end ActualForkTree

/-- The exact adversarial-source obstruction on a fixed ordinary
binary cell tree. Independent of the freshness or size of a proposed
one-label endpoint. -/
theorem non_hfinbw_blocks_followers (J : SetIdeal ℕ) (hJ : ¬ HereditaryCantorFinBW J)
    (C : BinaryCells) :
    ∃ Q : Set ℕ, Positive J Q ∧ ∃ c : ℕ → Sacks.Space, ∃ f : ℕ → ℕ,
      Function.Injective f ∧ (∀ n, f n ∈ C.held (PiNat.res (c n) n)) ∧
      ∀ R ⊆ Q, ∀ x : Sacks.Space,
        (∀ k, AlmostSubset (f '' R) (C.held (PiNat.res x k))) → ¬ Positive J R := by
  classical
  unfold HereditaryCantorFinBW at hJ
  push Not at hJ
  obtain ⟨Q,hQ,c,hn⟩ := hJ
  obtain ⟨f,hi,hf⟩ := C.adversarial_injection c
  refine ⟨Q,hQ,c,f,hi,hf,?_⟩
  intro R hR x hfollow hp
  exact hn R hR hp x (C.follower_converges hi hf R x hfollow)

theorem non_hfinbw_blocks_actual_followers {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {E : Set (Set ℕ)} (T : ActualForkTree α E) (J : SetIdeal ℕ)
    (hJ : ¬ HereditaryCantorFinBW J) :
    ∃ Q : Set ℕ, Positive J Q ∧ ∃ c : ℕ → Sacks.Space, ∃ f : ℕ → ℕ,
      Function.Injective f ∧ (∀ n, f n ∈ T.held (PiNat.res (c n) n)) ∧
      ∀ R ⊆ Q, ∀ x : Sacks.Space,
        (∀ k, AlmostSubset (f '' R) (T.held (PiNat.res x k))) → ¬ Positive J R :=
  non_hfinbw_blocks_followers J hJ T.binaryCells

/-- Any receiver that can extract a positive ordinary-path follower
for every injective presentation into the same fixed physical raw
necessarily has hereditary Cantor FinBW. -/
theorem universal_actual_follower_implies_hfinbw {α : Type*}
    [LinearOrder α] [WellFoundedLT α] {E : Set (Set ℕ)}
    (T : ActualForkTree α E) (J : SetIdeal ℕ)
    (receive : ∀ Q : Set ℕ, Positive J Q → ∀ f : ℕ → ℕ, Function.Injective f →
      (∀ n, f n ∈ T.held []) →
      ∃ R ⊆ Q, Positive J R ∧ ∃ x : Sacks.Space,
        ∀ k, AlmostSubset (f '' R) (T.held (PiNat.res x k))) :
    HereditaryCantorFinBW J := by
  intro Q hQ c
  obtain ⟨f,hf,hm⟩ := T.binaryCells.adversarial_injection c
  have hroot (n : ℕ) : f n ∈ T.held [] :=
    T.binaryCells.branch_subset (c n) (Nat.zero_le n) (hm n)
  obtain ⟨R,hR,hp,x,hx⟩ := receive Q hQ f hf hroot
  exact ⟨R,hR,hp,x,T.binaryCells.follower_converges hf hm R x hx⟩

end Formalizations.MeetingMADBoundary
