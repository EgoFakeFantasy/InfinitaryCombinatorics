import InfinitaryCombinatorics.MAD.LaflammeBlocks

/-!
# Fusing avoidance strategies

Miller, arXiv:1204.5198, Lemmas 5–6 and Theorem 8, applied to the filter
of finite blocks avoiding a small set. We use sufficient strategies that
remember just the round number and the accumulated finite subset. This
lets a single small set at round n combine every strategy planted at any
of the first n+1 positions. A witness for a positive set is an actual Baire
real; the finite prefix below is stored in reverse order.
-/

namespace InfinitaryCombinatorics.SetIdeal.Laflamme
open Set
variable {J : SetIdeal ℕ}

abbrev Param := (ℕ → ℕ) → (ℕ → Bool)
abbrev Plan (J : SetIdeal ℕ) := ℕ → Finset ℕ → Move J

/-- All legal cumulative runs from initial block b. Empty increments are allowed. -/
def Follows (g : Plan J) (b : Finset ℕ) (a : ℕ → Finset ℕ) : Prop :=
  a 0 = b ∧ Monotone a ∧ ∀ n,
    Disjoint ((a (n+1) : Set ℕ) \ (a n : Set ℕ)) (g n (a n)).val

/-- Every plan has a run covering a set with a parameter extending t. -/
def Rich (J : SetIdeal ℕ) (f : Param) (t : List ℕ) (b : Finset ℕ) : Prop :=
  ∀ g : Plan J, ∃ a, Follows g b a ∧ ∃ y : ℕ → ℕ, past y t.length = t ∧
    {i | f y i = true} ⊆ ⋃ n, (a n : Set ℕ)

/-- From a dual-positive starting point we can demand at least one more
digit and a new rich finite block inside the same prospective small set. -/
def Next (J : SetIdeal ℕ) (f : Param) (t : List ℕ) (b : Finset ℕ) : Prop :=
  Demand J fun B => (b : Set ℕ) ⊆ B →
    ∃ m : ℕ, ∃ c : Finset ℕ, (c : Set ℕ) ⊆ B ∧ Rich J f (m :: t) c

variable {f : Param} {t : List ℕ} {b : Finset ℕ}

private theorem blocked (hj : J.IsProper) (hn : ¬ Next J f t b) :
    ∃ a : Move J, ∀ s : Finset ℕ, Disjoint (s : Set ℕ) a.val → ¬ Next J f t (b ∪ s) := by
  classical
  by_contra! h
  apply hn
  let P (s : Finset ℕ) (B : Set ℕ) := ((↑(b ∪ s) : Set ℕ) ⊆ B) →
    ∃ m : ℕ, ∃ c : Finset ℕ, (c : Set ℕ) ⊆ B ∧ Rich J f (m :: t) c
  have d (a : Move J) : ∃ s : Finset ℕ, s.Nonempty ∧
      Disjoint (s : Set ℕ) a.val ∧ Demand J (P s) := by
    obtain ⟨s,hs,hnext⟩ := h a
    refine ⟨s,Finset.nonempty_iff_ne_empty.mpr ?_,hs,hnext⟩
    rintro rfl
    exact hn (by simpa using hnext)
  refine (demand_step hj P d).mono ?_
  rintro B ⟨s,hs,hp⟩ hb
  exact hp (by simpa only [Finset.coe_union] using union_subset hb hs)

/-- Simultaneous finite unions, also for nonempty or empty subhistories. -/
private theorem addMoves {ι : Type} (u : Finset ι) (g : ι → Move J) :
    J.Small (· ∈ (⋃ i ∈ u, (g i).val)) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using J.empty_small
  | @insert i u _ ih =>
    refine J.subset_small (J.union_small (g i).property ih) ?_
    intro x hx
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp hx
    rcases Finset.mem_insert.mp hj with rfl | hu
    · exact Or.inl h
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,hu,h⟩)

/-- If a condition is rich, its extension demand is certified by countably
many rows. The tail at position m refutes the plan for digit m. -/
theorem Rich.next (h : Rich J f t b) (hj : J.IsProper) : Next J f t b := by
  classical
  by_contra hn
  have mk (c : Finset ℕ) : ∃ a : Move J, ¬ Next J f t c →
      ∀ s : Finset ℕ, Disjoint (s : Set ℕ) a.val → ¬ Next J f t (c ∪ s) := by
    by_cases h' : Next J f t c
    · exact ⟨⟨∅,J.empty_small⟩,fun he => False.elim (he h')⟩
    · exact (blocked hj h').imp fun _ ha _ => ha
  choose stop hc using mk
  have avoid (m : ℕ) (c : Finset ℕ) : ∃ g : Plan J, ¬ Next J f t c →
      ∀ a, Follows g c a → ∀ y : ℕ → ℕ, past y (m :: t).length = m :: t →
        ¬ {i | f y i = true} ⊆ ⋃ n, (a n : Set ℕ) := by
    by_cases h' : Next J f t c
    · exact ⟨fun _ _ => ⟨∅,J.empty_small⟩,fun he => False.elim (he h')⟩
    have bad : ¬ Rich J f (m :: t) c := fun hr =>
      h' (demand_true hj (fun _ he => ⟨m,c,he,hr⟩))
    unfold Rich at bad
    push Not at bad
    exact bad.imp fun _ he _ => he
  choose g hg using avoid
  let rows (n : ℕ) (c : Finset ℕ) :=
    (Finset.range (n+1)) ×ˢ c.powerset
  let entry (n : ℕ) (c : Finset ℕ) (p : ℕ × Finset ℕ) :=
    g p.1 p.2 (n-p.1) c
  let H : Plan J := fun n c =>
    ⟨(stop c).val ∪ (⋃ i ∈ rows n c, (entry n c i).val),
      J.union_small (stop c).property (addMoves (rows n c) (entry n c))⟩
  obtain ⟨a,⟨h₀,mono,hdis⟩,y,hy,hsub⟩ := h H
  have bad (n : ℕ) : ¬ Next J f t (a n) := by
    induction n with
    | zero => rwa [h₀]
    | succ n ih =>
      have hs : Disjoint (↑(a (n+1) \ a n) : Set ℕ) (stop (a n)).val := by
        rw [Finset.coe_sdiff]
        exact (hdis n).mono_right subset_union_left
      have he := hc (a n) ih _ hs
      rwa [Finset.union_sdiff_of_subset (mono (Nat.le_succ n))] at he
  let m := y t.length
  have follows : Follows (g m (a m)) (a m) (fun j => a (m+j)) := by
    refine ⟨by simp,fun i j hij => mono (Nat.add_le_add_left hij m),fun j => ?_⟩
    have hp : (m,a m) ∈ rows (m+j) (a (m+j)) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by change m < m+j+1; omega),
        Finset.mem_powerset.mpr (mono (Nat.le_add_right _ _))⟩
    have sub : (entry (m+j) (a (m+j)) (m,a m)).val ⊆ (H (m+j) (a (m+j))).val :=
      fun _ hx => Or.inr (mem_iUnion₂.mpr ⟨_,hp,hx⟩)
    have hd := (hdis (m+j)).mono_right sub
    simpa [entry, Nat.add_assoc] using hd
  refine hg m (a m) (bad m) _ follows y ?_ ?_
  · simp [past,hy,m]
  · intro i hi
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hsub hi)
    exact mem_iUnion.mpr ⟨n,mono (Nat.le_add_left _ _) hn⟩

end InfinitaryCombinatorics.SetIdeal.Laflamme
