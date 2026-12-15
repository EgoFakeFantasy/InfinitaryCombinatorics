import InfinitaryCombinatorics.MAD.EarlyTraces

/-! Extension at a fresh splitting node, with literal containment. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A B : Set (Set ℕ)} {s : Set ℕ}

variable {X : SIndex → Set ℕ}


theorem node_escape {D : Set (Set ℕ)} (hd : D.Countable)
    (hx : PositiveSplitters (range X)) (ha : ADFamily A) (hc : #A < 𝔠)
    (hn : A.Pairwise (DistinctNodes X D)) (hs : ¬ InIdeal A s)
    (hsa : R0.splittingNumber ≤ almostDisjointnessNumber) :
    ∃ b ⊆ s, b.Infinite ∧ b ∈ Orthogonal A ∧ ∀ a ∈ A, ¬ SameNode X b a := by
  classical
  obtain ⟨Q,d,f,h0,hQ,hpos,eq,hmin,hfree⟩ := fresh_branch hx ha hc hs
  obtain ⟨E,he,he'⟩ := positive_diagonal ha hQ hpos
  obtain ⟨z,hz⟩ := split_index_bound d
  let C (n) := {a ∈ traces A (Q n) | R0.Splits (X (d n)) a}
  have bound : #(traces A E) < almostDisjointnessNumber := by
    have sub : traces A E ⊆ ⋃ n, C n := by
      rintro a ⟨ham,hi⟩
      have meet (n) : (Q n ∩ a).Infinite :=
        by apply (hi.diff (he' n)).mono; exact (fun _ h => ⟨not_not.mp (fun h' => h.2 ⟨h.1.1,h'⟩),h.1.2⟩)
      by_contra h
      apply hfree a ham
      intro n
      have hi' := meet (n+1)
      rw [eq] at hi'
      exact ⟨by apply hi'.mono; exact fun _ he => ⟨he.2,he.1.2⟩,
        fun h' => h (mem_iUnion.mpr ⟨n,⟨ham,meet n⟩,h'⟩)⟩
    apply (mk_le_mk_of_subset sub).trans_lt
    have hlt : #(Iio z) < R0.splittingNumber := lt_ord.mp (Ordinal.typein_lt_self _)
    exact (union_bound (le_max_left _ _) (mk_nat.trans_le (le_max_left _ _))
      C (fun n => early_traces hd ha hn (hz n) (hmin n))).trans_lt
      ((max_lt aleph0_lt_splittingNumber hlt).trans_le hsa)
  obtain ⟨b,hb,hi,ho⟩ := escape_of_small_traces ha he bound
  let t := b ∩ s
  have hq (n) := (almostSubset_of_subset hb).trans (he' n)
  have hi' : t.Infinite := by
    have h := hq 0
    rw [h0] at h
    apply (hi.diff h).mono
    exact fun _ hx => ⟨hx.1,not_not.mp (fun h' => hx.2 ⟨hx.1,h'⟩)⟩
  have ht : t ∈ Orthogonal A := fun a ham => (ho a ham).subset
    (fun _ h => ⟨h.1.1,h.2⟩)
  have htq (n) : AlmostSubset t (Q n) := (almostSubset_of_subset inter_subset_left).trans (hq n)
  refine ⟨t,inter_subset_right,hi',ht,fun a ham h => ?_⟩
  obtain ⟨i,hsp,hsa',hpath⟩ := h
  apply hfree a ham
  intro n
  have hdir : AlmostSubset t (side (X (d n)) (f n)) := by
    have h := htq (n+1)
    rw [eq] at h
    exact h.trans (almostSubset_of_subset inter_subset_right)
  have hlt : d n < i := by
    rcases lt_trichotomy (d n) i with h | h | h
    · exact h
    · subst i
      have hh := (split_sides _ _).mp hsp (!(f n))
      rw [side_flip] at hh
      exact (hh hdir).elim
    · obtain ⟨v,hv⟩ := small_side (hmin n i h)
      apply False.elim
      have hf := orthogonal_generated_iff.mpr ht (Q n ∩ side (X i) v) hv
      apply (split_sides _ _).mp hsp v
      apply ((htq n).union hf).subset
      intro x he
      by_cases hx' : x ∈ Q n
      · exact Or.inr ⟨he.1,hx',he.2⟩
      · exact Or.inl ⟨he.1,hx'⟩
  obtain ⟨v,hv,hv'⟩ := hpath _ hlt
  have heq : v = !(f n) := by
    have ne : v ≠ f n := by
      rintro rfl
      exact hi' ((hv.union hdir).subset fun _ h =>
        or_iff_not_imp_left.mpr fun he => ⟨h,fun h' => he ⟨h,h'⟩⟩)
    revert ne
    cases v <;> cases f n <;> simp
  rw [heq,side_flip] at hv'
  exact ⟨by apply ((ha.1 _ ham).diff hv').mono; exact (fun _ h => ⟨h.1,not_not.mp
    (fun h' => h.2 ⟨h.1,h'⟩)⟩),fun h => by
      have hh := (split_sides _ _).mp h (!(f n))
      rw [side_flip] at hh
      exact hh hv'⟩

end InfinitaryCombinatorics.MADTheory
