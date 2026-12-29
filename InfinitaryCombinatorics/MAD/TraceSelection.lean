import InfinitaryCombinatorics.MAD.CommonBlockTests

/-!
# Simultaneous trace extensions

At stage k we meet the first k+1 tests. Each new finite witness is
required to lie in the outputs of points from all the current open
sets. Requiring these coordinates to stay present leaves those sets
open and nonempty, so the next test can use them again.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

/-- A block in the chosen domain witnesses failure of the level k test
on each of the first k+1 restrictions. -/
def TraceWitness (C : ℕ → Set ℕ) (B : ℕ → ℕ → Set ℕ → Prop)
    (Y : Set ℕ) (f : ℕ → Set ℕ) (k : ℕ) (V : Set ℕ) : Prop :=
  V ⊆ Y ∧ ∀ i ≤ k, ∃ n, ¬ B k n ((V ∩ f i) ∩ C n)

variable {J : SetIdeal ℕ} {C : ℕ → Set ℕ} {B : ℕ → ℕ → Set ℕ → Prop}
  {X : Type} [TopologicalSpace X] {D : X → Set ℕ} {Y : Set ℕ}
  {f : ℕ → Set ℕ} {S : Set X}

/-- Preserve the bits at E while requiring all bits at V to be set. -/
private def traceWindow (D : X → Set ℕ) (E V : Set ℕ) (p : X) : Set X :=
  {x | V ⊆ D x ∧ ∀ i ∈ E, (i ∈ D x ↔ i ∈ D p)}

private theorem traceWindow_open (op : ∀ i, IsClopen {x | i ∈ D x})
    {E V : Set ℕ} (fe : E.Finite) (fv : V.Finite) (p : X) :
    IsOpen (traceWindow D E V p) := by
  have agree (i : ℕ) : IsOpen {x | i ∈ D x ↔ i ∈ D p} := by
    by_cases hi : i ∈ D p
    · simpa only [hi,iff_true] using (op i).isOpen
    · simp only [hi,iff_false]
      exact (op i).isClosed.isOpen_compl
  have eq : traceWindow D E V p =
      (⋂ i ∈ V, {x | i ∈ D x}) ∩ (⋂ i ∈ E, {x | i ∈ D x ↔ i ∈ D p}) := by
    ext x
    simp only [traceWindow,mem_ofPred_eq,mem_inter_iff,mem_iInter,Set.subset_def]
  rw [eq]
  exact (fv.isOpen_biInter fun i _ => (op i).isOpen).inter
    (fe.isOpen_biInter fun i _ => agree i)

/-- The extension step for trace coding, with centres in the dense set S. -/
theorem trace_selection_step (h : BlockPresentation J C B) (hj : Admissible J)
    (rich : ∀ U : Set X, IsOpen U → U.Nonempty → ∀ W ⊆ Y, Positive J W →
      ¬ BlockPresentation.Bounded C B D U W)
    (op : ∀ i, IsClopen {x | i ∈ D x}) (dense : Dense S)
    (pos : ∀ i, Positive J (Y ∩ f i))
    (thin : ∀ i, ∀ x ∈ S, J.Small (· ∈ (f i ∩ D x ∩ Y : Set ℕ)))
    (k : ℕ) (E : Set ℕ) (fe : E.Finite) (M : Set S) (fm : M.Finite) (_ne : M.Nonempty) :
    ∃ V : Set ℕ, V.Finite ∧ V.Nonempty ∧ Disjoint V E ∧ TraceWitness C B Y f k V ∧
      (∀ x ∈ M, Disjoint V (D x.val)) ∧
      ∀ x ∈ M, ∃ y : S, V ⊆ D y.val ∧ ∀ i ∈ E, (i ∈ D y.val ↔ i ∈ D x.val) := by
  let fresh (A : Set S) := {n ∈ Y | n ∉ E ∧ ∀ p ∈ A, n ∉ D p.val}
  have room (i : ℕ) (A : Set S) (fa : A.Finite) : Positive J (fresh A ∩ f i) := by
    induction A,fa using Set.Finite.induction_on with
    | empty =>
      intro small
      apply pos i
      apply J.subset_small (J.union_small (hj.finite_small fe) small)
      intro n hn
      by_cases he : n ∈ E
      · exact Or.inl he
      exact Or.inr ⟨⟨hn.1,he,fun _ m => False.elim m⟩,hn.2⟩
    | @insert p A _ _ ih =>
      intro small
      apply ih
      apply J.subset_small (J.union_small (thin i p.val p.property) small)
      intro n hn
      by_cases hd : n ∈ D p.val
      · exact Or.inl ⟨⟨hn.2,hd⟩,hn.1.1⟩
      refine Or.inr ⟨⟨hn.1.1,hn.1.2.1,fun q hq => ?_⟩,hn.2⟩
      rcases mem_insert_iff.mp hq with rfl | old
      · exact hd
      exact hn.1.2.2 q old
  let U (V : Set ℕ) (p : S) := traceWindow D E V p.val
  have meet (I : Set ℕ) (fin : I.Finite) :
      ∃ V : Set ℕ, V.Finite ∧ (I.Nonempty → V.Nonempty) ∧ V ⊆ fresh M ∧
        (∀ i ∈ I, ∃ n, ¬ B k n ((V ∩ f i) ∩ C n)) ∧ ∀ p ∈ M, (U V p).Nonempty := by
    induction I,fin using Set.Finite.induction_on with
    | empty =>
      exact ⟨∅,finite_empty,id,empty_subset _,fun _ m => False.elim m,
        fun p _ => ⟨p.val,empty_subset _,fun _ _ => Iff.rfl⟩⟩
    | @insert i I _ _ ih =>
      obtain ⟨V,fv,_,sub,prev,live⟩ := ih
      have good : ∀ W ∈ U V '' M, IsOpen W ∧ W.Nonempty := by
        rintro _ ⟨p,hp,rfl⟩
        exact ⟨traceWindow_open op fe fv p.val,live p hp⟩
      have inside : fresh M ∩ f i ⊆ Y := fun _ hn => hn.1.1
      obtain ⟨H,hs,fh,ne,⟨n,fail⟩,hit⟩ := common_block_test h hj rich inside
        (room i M fm) k (U V '' M) (fm.image _) good
      refine ⟨V ∪ H,fv.union fh,fun _ => ne.mono subset_union_right,
        union_subset sub (hs.trans inter_subset_left),?_,?_⟩
      · intro j hj'
        rcases mem_insert_iff.mp hj' with rfl | old
        · refine ⟨n,fun pass => fail (h.down ?_ pass)⟩
          exact fun _ m => ⟨⟨Or.inr m.1,(hs m.1).2⟩,m.2⟩
        obtain ⟨l,bad⟩ := prev j old
        refine ⟨l,fun pass => bad (h.down ?_ pass)⟩
        exact fun _ m => ⟨⟨Or.inl m.1.1,m.1.2⟩,m.2⟩
      intro p hp
      obtain ⟨x,hx,add⟩ := hit _ (mem_image_of_mem (U V) hp)
      exact ⟨x,union_subset hx.1 add,hx.2⟩
  obtain ⟨V,fv,ne,sub,tests,live⟩ := meet (Iic k) (finite_Iic k)
  refine ⟨V,fv,ne ⟨k,mem_Iic.mpr le_rfl⟩,disjoint_left.mpr fun _ m => (sub m).2.1,
    ⟨fun _ m => (sub m).1,tests⟩,fun p hp => disjoint_left.mpr fun _ m => (sub m).2.2 p hp,?_⟩
  intro p hp
  obtain ⟨x,hx,mem⟩ := dense.inter_open_nonempty (U V p)
    (traceWindow_open op fe fv p.val) (live p hp)
  exact ⟨⟨x,mem⟩,hx⟩

end InfinitaryCombinatorics.MADTheory
