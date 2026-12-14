import InfinitaryCombinatorics.Forcing.StationaryNames

/-! The closure-function test agrees with meeting every club
of countable subsets. Closing under all the rules for parameters
in the set yields the diagonal club needed for pressing down. -/
namespace InfinitaryCombinatorics.Forcing
open Set

variable {X : Type}

def CountableClub (C : Set (Set X)) : Prop :=
  (∀ A ∈ C, A.Countable) ∧
  (∀ A : Set X, A.Countable → ∃ B ∈ C, A ⊆ B) ∧
  ∀ a : ℕ → Set X, Monotone a → (∀ n, a n ∈ C) → (⋃ n, a n) ∈ C

theorem finite_stage {a : ℕ → Set X} (m : Monotone a) {s : Finset X}
    (h : (s : Set X) ⊆ ⋃ n, a n) : ∃ n, (s : Set X) ⊆ a n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ ih =>
    rw [Finset.coe_insert,insert_subset_iff] at h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h.1
    obtain ⟨j,hj⟩ := ih h.2
    refine ⟨max i j,?_⟩
    rw [Finset.coe_insert,insert_subset_iff]
    exact ⟨m (le_max_left _ _) hi,hj.trans (m (le_max_right _ _))⟩

theorem closure_club {F : Finset X → Set X} (c : ∀ s, (F s).Countable) :
    CountableClub {A : Set X | A.Countable ∧ ClosedUnder F A} := by
  refine ⟨fun A h => h.1,?_,?_⟩
  · intro A ca
    let step (B : Set X) := B ∪ ⋃ s ∈ {s : Finset X | (s : Set X) ⊆ B}, F s
    let a (n : ℕ) : Set X := Nat.rec A (fun _ => step) n
    have m : Monotone a := monotone_nat_of_le_succ (fun _ _ h => Or.inl h)
    have small (n) : (a n).Countable := by
      induction n with
      | zero => exact ca
      | succ n ih => exact ih.union ((countable_finsets ih).biUnion (fun s _ => c s))
    refine ⟨⋃ n, a n,⟨countable_iUnion small,?_⟩,subset_iUnion a 0⟩
    intro s hs x hx
    obtain ⟨n,hn⟩ := finite_stage m hs
    exact mem_iUnion.mpr ⟨n+1,Or.inr (mem_iUnion₂.mpr ⟨s,hn,hx⟩)⟩
  intro a m h
  refine ⟨countable_iUnion fun n => (h n).1,fun s hs => ?_⟩
  obtain ⟨n,hn⟩ := finite_stage m hs
  exact ((h n).2 s hn).trans (subset_iUnion a n)

theorem diagonal_club {F : X → Finset X → Set X} (small : ∀ x s, (F x s).Countable) :
    ∃ C : Set (Set X), CountableClub C ∧ ∀ A ∈ C, ∀ x ∈ A, ClosedUnder (F x) A := by
  classical
  let G (s : Finset X) := ⋃ x ∈ (s : Set X), ⋃ t ∈ (s.powerset : Set (Finset X)), F x t
  have c (s) : (G s).Countable := s.finite_toSet.countable.biUnion fun x _ =>
    s.powerset.finite_toSet.countable.biUnion fun t _ => small x t
  refine ⟨_,closure_club c,?_⟩
  intro A h x hx s hs y hy
  apply h.2 (insert x s) (by rw [Finset.coe_insert]; exact insert_subset hx hs)
  exact mem_iUnion₂.mpr ⟨x,Finset.mem_insert_self _ _,mem_iUnion₂.mpr
    ⟨s,Finset.mem_powerset.mpr (Finset.subset_insert _ _),hy⟩⟩

theorem countableStationary_iff {S : Set (Set X)} :
    CountableStationary S ↔ (∀ A ∈ S, A.Countable) ∧
      ∀ C, CountableClub C → (S ∩ C).Nonempty := by
  constructor
  · rintro ⟨small,stat⟩
    refine ⟨small,fun C club => ?_⟩
    have liftClub : ClubTraces (fun M E => M ∈ C ∧ E.Countable) := by
      refine ⟨fun M _ h => ⟨club.1 M h.1,h.2⟩,?_,?_⟩
      · intro A c F f
        obtain ⟨M,h,l⟩ := club.2.1 A c
        exact ⟨M,F,l,Subset.rfl,h,f⟩
      exact fun M E m _ h => ⟨club.2.2 M m (fun n => (h n).1),
        countable_iUnion fun n => (h n).2⟩
    obtain ⟨M,_,m,_,h⟩ := liftClub.hull (fun s : Finset X => (s : Set X))
      (fun s => s.finite_toSet.countable) (fun _ _ => ∅)
    obtain ⟨A,ha,cl⟩ := stat M (fun s => club.1 _ (h s).1.1)
    obtain ⟨a,mono,sub,cover⟩ := exhaust (small A ha)
    have eq : (⋃ n, M (a n)) = A := by
      refine Subset.antisymm (iUnion_subset fun n => cl _ (sub n)) ?_
      intro x hx
      obtain ⟨n,hn⟩ := cover {x} (by simpa using hx)
      exact mem_iUnion.mpr ⟨n,(h _).2.1 (hn (Finset.mem_singleton_self _))⟩
    refine ⟨A,ha,?_⟩
    rw [← eq]
    exact club.2.2 _ (m.comp mono) (fun n => (h (a n)).1.1)
  rintro ⟨small,meet⟩
  refine ⟨small,fun F f => ?_⟩
  obtain ⟨A,h,c⟩ := meet _ (closure_club f)
  exact ⟨A,h,c.2⟩


end InfinitaryCombinatorics.Forcing
