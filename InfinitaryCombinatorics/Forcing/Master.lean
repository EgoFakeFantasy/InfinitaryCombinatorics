import InfinitaryCombinatorics.Forcing.Closed
import InfinitaryCombinatorics.Forcing.FilterLinked

/-! Master conditions on a club of countable traces. The two
coordinates record the conditions and the subsets of the forcing.
Density and compatibility are computed in the whole preorder. -/
namespace InfinitaryCombinatorics.Forcing
open Set

variable {P : Type} [Preorder P]

def DenseInOrder (D : Set P) : Prop := ∀ p, ∃ q ≤ p, q ∈ D

def Master (q : P) (M : Set P) (E : Set (Set P)) : Prop :=
  ∀ D ∈ E, DenseInOrder D → ∀ r ≤ q, ∃ t ∈ D ∩ M, Compatible r t

/-- A club in the countable subsets of the disjoint union of
conditions and subsets, expressed without tagging the elements. -/
def ClubTraces (C : Set P → Set (Set P) → Prop) : Prop :=
  (∀ M E, C M E → M.Countable ∧ E.Countable) ∧
  (∀ A : Set P, A.Countable → ∀ F : Set (Set P), F.Countable →
    ∃ M E, A ⊆ M ∧ F ⊆ E ∧ C M E) ∧
  ∀ (M : ℕ → Set P) (E : ℕ → Set (Set P)), Monotone M → Monotone E →
    (∀ n, C (M n) (E n)) → C (⋃ n, M n) (⋃ n, E n)

def ProperOnClub (P : Type) [Preorder P] : Prop :=
  ∃ C : Set P → Set (Set P) → Prop, ClubTraces C ∧
    ∀ M E, C M E → ∀ p ∈ M, ∃ q ≤ p, Master q M E

def ClosedTrace (W : Set P → P → Set P) (M : Set P) (E : Set (Set P)) : Prop :=
  M.Countable ∧ E.Countable ∧ ∀ D ∈ E, ∀ p ∈ M, W D p ⊆ M

omit [Preorder P] in
theorem closedTrace_club {W : Set P → P → Set P}
    (small : ∀ D p, (W D p).Countable) : ClubTraces (ClosedTrace W) := by
  refine ⟨fun _ _ h => ⟨h.1,h.2.1⟩,?_,?_⟩
  · intro A ca F cf
    let step (s : Set P) := s ∪ ⋃ D ∈ F, ⋃ p ∈ s, W D p
    let T (n : ℕ) : Set P := Nat.rec A (fun _ => step) n
    have ct (n) : (T n).Countable := by
      induction n with
      | zero => exact ca
      | succ n ih => exact ih.union (cf.biUnion fun D _ => ih.biUnion (fun p _ => small D p))
    refine ⟨⋃ n, T n,F,subset_iUnion T 0,Subset.rfl,countable_iUnion ct,cf,?_⟩
    intro D hd p hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp hp
    exact fun t ht => mem_iUnion.mpr ⟨n+1,Or.inr (mem_iUnion₂.mpr
      ⟨D,hd,mem_iUnion₂.mpr ⟨p,hn,ht⟩⟩)⟩
  intro M E m e h
  refine ⟨countable_iUnion fun n => (h n).1,countable_iUnion fun n => (h n).2.1,?_⟩
  intro D hd p hp
  obtain ⟨i,hi⟩ := mem_iUnion.mp hd
  obtain ⟨j,hj⟩ := mem_iUnion.mp hp
  exact ((h (max i j)).2.2 D (e (le_max_left _ _) hi) p
    (m (le_max_right _ _) hj)).trans (subset_iUnion M _)

theorem CCC.properOnClub (cc : CCC P) : ProperOnClub P := by
  have get (D : Set P) : ∃ A : Set P, A.Countable ∧
      (DenseInOrder D → A ⊆ D ∧ ∀ r, ∃ t ∈ A, Compatible r t) := by
    by_cases d : DenseInOrder D
    · obtain ⟨A,sub,anti,pred⟩ := predense_antichain d
      exact ⟨A,cc A anti,fun _ => ⟨sub,pred⟩⟩
    exact ⟨∅,countable_empty,fun h => (d h).elim⟩
  choose A cnt hit using get
  refine ⟨_,closedTrace_club (W := fun D _ => A D) (fun D _ => cnt D),
    fun M E h p hp => ⟨p,le_rfl,?_⟩⟩
  intro D hd d r _
  obtain ⟨t,ht,c⟩ := (hit D d).2 r
  exact ⟨t,⟨(hit D d).1 ht,h.2.2 D hd p hp ht⟩,c⟩

/-- Enumerate exactly the dense requirements, allowing repetitions.
If there are none, insert the whole forcing. -/
theorem enumerate_dense {E : Set (Set P)} (small : E.Countable) :
    ∃ d : ℕ → Set P, (∀ n, DenseInOrder (d n) ∧ (d n = univ ∨ d n ∈ E)) ∧
      ∀ D ∈ E, DenseInOrder D → ∃ n, d n = D := by
  let A := insert (univ : Set P) {D ∈ E | DenseInOrder D}
  haveI : Countable A := ((small.mono (show {D ∈ E | DenseInOrder D} ⊆ E from
    fun _ h => h.1)).insert univ).to_subtype
  haveI : Nonempty A := ⟨⟨univ,Or.inl rfl⟩⟩
  obtain ⟨f,sur⟩ := exists_surjective_nat A
  refine ⟨fun n => (f n).val,fun n => ?_,fun D hd d => ?_⟩
  · rcases (f n).property with h|h
    · exact ⟨by change DenseInOrder (f n).val; rw [h]; exact fun p => ⟨p,le_rfl,mem_univ _⟩,Or.inl h⟩
    exact ⟨h.2,Or.inr h.1⟩
  obtain ⟨n,hn⟩ := sur ⟨D,Or.inr ⟨hd,d⟩⟩
  exact ⟨n,congrArg Subtype.val hn⟩

/-- A fusion criterion. The auxiliary closure K is fixed before
choosing a trace. At each level g can make a different decision
at every node in the trace. -/
theorem ProperOnClub.of_meeting {K : P → Set P} (small : ∀ r, (K r).Countable)
    (meet : ∀ M : Set P, M.Countable → (∀ r ∈ M, K r ⊆ M) →
      ∀ p ∈ M, ∀ g : ℕ → P → P, (∀ n r, g n r ≤ r) → (∀ n r, r ∈ M → g n r ∈ M) →
        ∃ q ≤ p, ∀ n, ∀ r ≤ q, ∃ s ∈ M, Compatible r (g n s)) :
    ProperOnClub P := by
  classical
  have get (D : Set P) (p : P) : ∃ q ≤ p, DenseInOrder D → q ∈ D := by
    by_cases d : DenseInOrder D
    · obtain ⟨q,l,h⟩ := d p
      exact ⟨q,l,fun _ => h⟩
    exact ⟨p,le_rfl,fun h => (d h).elim⟩
  choose f l hit using get
  refine ⟨_,closedTrace_club (W := fun D p => insert (f D p) (K p))
      (fun _ p => (small p).insert _),
    fun M E h p hp => ?_⟩
  rcases E.eq_empty_or_nonempty with empty|⟨A,ha⟩
  · subst E
    exact ⟨p,le_rfl,fun _ hd => (notMem_empty _ hd).elim⟩
  have cl : ∀ r ∈ M, K r ⊆ M := fun r hr _ h' => h.2.2 A ha r hr (Or.inr h')
  obtain ⟨d,ds,onto⟩ := enumerate_dense h.2.1
  let g (n : ℕ) (r : P) := if d n = univ then r else f (d n) r
  have step (n) (r) : g n r ≤ r ∧ g n r ∈ d n ∧ (r ∈ M → g n r ∈ M) := by
    unfold g
    split
    · rename_i e
      exact ⟨le_rfl,by rw [e]; exact mem_univ _,id⟩
    · rename_i ne
      exact ⟨l _ _,hit _ _ (ds n).1,fun hr => h.2.2 _ ((ds n).2.resolve_left ne) r hr (Or.inl rfl)⟩
  obtain ⟨q,l',pred⟩ := meet M h.1 cl p hp g (fun n r => (step n r).1)
    (fun n r => (step n r).2.2)
  refine ⟨q,l',?_⟩
  intro D hd dense r rq
  obtain ⟨n,rfl⟩ := onto D hd dense
  obtain ⟨s,hs,c⟩ := pred n r rq
  exact ⟨g n s,⟨(step n s).2.1,(step n s).2.2 hs⟩,c⟩

theorem CountablyClosed.properOnClub (closed : CountablyClosed P) : ProperOnClub P := by
  apply ProperOnClub.of_meeting (K := fun _ => ∅) (fun _ => countable_empty)
  intro M _ _ p hp g le keep
  let T (n : ℕ) : P := Nat.rec p g n
  have mem (n) : T n ∈ M := by
    induction n with
    | zero => exact hp
    | succ n ih => exact keep n _ ih
  obtain ⟨q,b⟩ := closed T (antitone_nat_of_succ_le fun n => le n _)
  exact ⟨q,b 0,fun n r rq => ⟨T n,mem n,r,le_rfl,rq.trans (b (n+1))⟩⟩

end InfinitaryCombinatorics.Forcing
