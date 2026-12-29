import InfinitaryCombinatorics.MAD.CantorFinBW

/-!
# The P-ideal of pseudointersections of a sequence

The diagonal pseudounion works for arbitrary sequences. For a decreasing
sequence, positivity of all the levels of a trace detects an active trace
against a P⁺ ideal. Applying the same criterion outside a proposed maximum
reduces maximality to a single level of the sequence.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set

/-- The sets almost contained in every term of the sequence A. -/
def chainPIdeal (A : ℕ → Set ℕ) : SetIdeal ℕ where
  Small s := ∀ n, AlmostSubset {i | s i} (A n)
  empty_small := by simp [AlmostSubset]
  subset_small hs h n := (hs n).subset fun i m => ⟨h i m.1,m.2⟩
  union_small hs ht n := ((hs n).union (ht n)).subset fun _ m =>
    m.1.imp (fun h => ⟨h,m.2⟩) (fun h => ⟨h,m.2⟩)

theorem chainPIdeal_small (A : ℕ → Set ℕ) (s : Set ℕ) :
    (chainPIdeal A).Small (· ∈ s) ↔ ∀ n, AlmostSubset s (A n) := Iff.rfl

theorem chainPIdeal_singleton_small (A : ℕ → Set ℕ) (i : ℕ) :
    (chainPIdeal A).Small (· ∈ ({i} : Set ℕ)) :=
  fun _ => (finite_singleton i).subset sdiff_subset

theorem chainPIdeal_proper_iff (A : ℕ → Set ℕ) :
    (chainPIdeal A).IsProper ↔ ∃ n, (A n)ᶜ.Infinite := by
  change (¬ ∀ n, AlmostSubset univ (A n)) ↔ _
  constructor
  · intro h
    obtain ⟨n,hn⟩ := not_forall.mp h
    exact ⟨n,fun fin => hn (fin.subset fun _ m => m.2)⟩
  · rintro ⟨n,hn⟩ h
    exact hn ((h n).subset fun _ m => ⟨trivial,m⟩)

/-- In row i keep exactly the points passing the first i+1 tests.
Each row loses finitely many points, and for a fixed test only finitely
many earlier rows can contribute errors. -/
theorem chainPIdeal_pIdeal (A : ℕ → Set ℕ) : PIdeal (chainPIdeal A) := by
  intro s hs
  have fin (i n) : (s i \ A n).Finite := (chainPIdeal_small A _).mp (hs i) n
  let D := {x | ∃ i, x ∈ s i ∧ ∀ n ≤ i, x ∈ A n}
  refine ⟨D,(chainPIdeal_small A D).mpr (fun n => ?_),fun i => ?_⟩
  · apply ((finite_lt_nat n).biUnion fun i _ => fin i n).subset
    rintro x ⟨⟨i,hx,pass⟩,bad⟩
    exact mem_iUnion₂.mpr ⟨i,lt_of_not_ge (fun le => bad (pass n le)),hx,bad⟩
  · apply ((finite_Iic i).biUnion fun n _ => fin i n).subset
    rintro x ⟨hx,miss⟩
    by_contra no
    exact miss ⟨i,hx,fun n le => Classical.byContradiction fun bad =>
      no (mem_iUnion₂.mpr ⟨n,le,hx,bad⟩)⟩

/-- A single K-small subset of T contains every K-small trace on T modulo J. -/
def HasTraceMaximum (K J : SetIdeal ℕ) (T : Set ℕ) : Prop :=
  ∃ D ⊆ T, K.Small (· ∈ D) ∧
    ∀ E : Set ℕ, K.Small (· ∈ E) → AlmostIncluded J (E ∩ T) D

/-- Some K-small set has a J-positive trace on T. -/
def TraceActive (K J : SetIdeal ℕ) (T : Set ℕ) : Prop :=
  ∃ E : Set ℕ, K.Small (· ∈ E) ∧ Positive J (E ∩ T)

variable {A : ℕ → Set ℕ} {J : SetIdeal ℕ} {T : Set ℕ}

private theorem trace_at_level (hj : Admissible J) {E : Set ℕ}
    (he : (chainPIdeal A).Small (· ∈ E)) (n : ℕ) :
    AlmostIncluded J (E ∩ T) (T ∩ A n) := by
  apply hj.finite_small
  exact ((chainPIdeal_small A E).mp he n).subset fun _ m =>
    ⟨m.1.1,fun a => m.2 ⟨m.1.2,a⟩⟩

theorem traceActive_chainPIdeal_iff (dec : Antitone A) (hj : Admissible J)
    (hp : PositivePseudointersections J) :
    TraceActive (chainPIdeal A) J T ↔ ∀ n, Positive J (T ∩ A n) := by
  constructor
  · rintro ⟨E,he,pos⟩ n small
    apply pos
    apply J.subset_small (J.union_small (trace_at_level (T := T) hj he n) small)
    exact fun _ m => or_iff_not_imp_right.mpr fun no => ⟨m,no⟩
  · intro pos
    have down : Antitone (fun n => T ∩ A n) :=
      fun _ _ le _ m => ⟨m.1,dec le m.2⟩
    obtain ⟨R,large,sub⟩ := hp _ down pos
    refine ⟨R,(chainPIdeal_small A R).mpr (fun n =>
      (sub n).trans (almostSubset_of_subset inter_subset_right)),?_⟩
    intro small
    apply large
    apply J.subset_small (J.union_small (hj.finite_small (sub 0)) small)
    exact fun _ m => or_iff_not_imp_right.mpr fun no => ⟨m,fun t => no ⟨m,t.1⟩⟩

theorem hasTraceMaximum_chainPIdeal_iff (dec : Antitone A) (hj : Admissible J)
    (hp : PositivePseudointersections J) :
    HasTraceMaximum (chainPIdeal A) J T ↔
      ∃ D ⊆ T, (chainPIdeal A).Small (· ∈ D) ∧ ∃ n, AlmostIncluded J (T ∩ A n) D := by
  constructor
  · rintro ⟨D,sub,small,top⟩
    refine ⟨D,sub,small,?_⟩
    by_contra no
    have pos (n) : Positive J ((T \ D) ∩ A n) := fun h =>
      no ⟨n,J.subset_small h fun _ m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩⟩
    obtain ⟨E,he,large⟩ := (traceActive_chainPIdeal_iff (T := T \ D) dec hj hp).mpr pos
    exact large (J.subset_small (top E he) fun _ m => ⟨⟨m.1,m.2.1⟩,m.2.2⟩)
  · rintro ⟨D,sub,small,n,bound⟩
    exact ⟨D,sub,small,fun _ he => (trace_at_level (T := T) hj he n).trans bound⟩

end InfinitaryCombinatorics.SetIdeal
