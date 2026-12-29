import InfinitaryCombinatorics.MAD.BlockPresentation
import InfinitaryCombinatorics.MAD.BlockAssembly

/-!
# Common finite witnesses to failure of a block test

For one parameter set, assemble witnesses of increasing difficulty so
each block sees at most one witness. This gives a positive restriction
whose trace on each block is covered by a single output. That property
persists under restriction, so finitely many parameter sets can be
handled before choosing the final block.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

variable {J : SetIdeal ℕ} {C : ℕ → Set ℕ} {B : ℕ → ℕ → Set ℕ → Prop}

private theorem covered_block_traces {X : Type} {D : X → Set ℕ} {U : Set X} {W : Set ℕ}
    (h : BlockPresentation J C B) (hj : Admissible J)
    (unbounded : ¬ BlockPresentation.Bounded C B D U W) :
    ∃ T ⊆ W, Positive J T ∧ ∀ n, ∃ p ∈ U, T ∩ C n ⊆ D p := by
  let P (k : ℕ) (V : Set ℕ) :=
    V ⊆ W ∧ (∃ p ∈ U, V ⊆ D p) ∧ ∃ n, V ⊆ C n ∧ ¬ B k n V
  have step (k : ℕ) (F : Set ℕ) (fin : F.Finite) :
      ∃ V : Set ℕ, V.Finite ∧ Disjoint V F ∧ P k V := by
    have diff : (W \ (W \ F)).Finite := by
      apply fin.subset
      intro i hi
      exact Classical.byContradiction fun hn => hi.2 ⟨hi.1,hn⟩
    obtain ⟨p,hp,n,fail⟩ : ∃ p ∈ U, ∃ n, ¬ B k n ((D p ∩ (W \ F)) ∩ C n) := by
      by_contra! all
      exact unbounded (h.restrict_almost hj diff ⟨k,all⟩)
    refine ⟨(D p ∩ (W \ F)) ∩ C n,(h.finite n).subset inter_subset_right,?_,
      fun _ hv => hv.1.2.1,⟨p,hp,fun _ hv => hv.1.1⟩,n,inter_subset_right,fail⟩
    exact disjoint_left.mpr fun _ hv => hv.1.2.2
  obtain ⟨S,pass,trace⟩ := assemble_blocks h.finite h.locallyFinite P step
  refine ⟨⋃ k, S k,iUnion_subset (fun k => (pass k).1),?_,?_⟩
  · intro small
    obtain ⟨k,hk⟩ := (h.small _).mp small
    obtain ⟨n,sub,fail⟩ := (pass k).2.2
    exact fail (h.down (subset_inter (subset_iUnion S k) sub) (hk n))
  intro n
  obtain ⟨k,hk⟩ := trace n
  obtain ⟨p,hp,sub⟩ := (pass k).2.1
  exact ⟨p,hp,hk.trans sub⟩

/-- A nonempty finite witness at any requested level can be covered by
one output from each of finitely many prescribed nonempty open sets. -/
theorem common_block_test {X : Type} [TopologicalSpace X] {D : X → Set ℕ} {Y : Set ℕ}
    (h : BlockPresentation J C B) (hj : Admissible J)
    (rich : ∀ U : Set X, IsOpen U → U.Nonempty → ∀ W ⊆ Y, Positive J W →
      ¬ BlockPresentation.Bounded C B D U W)
    {W : Set ℕ} (sub : W ⊆ Y) (pos : Positive J W) (k : ℕ)
    (F : Set (Set X)) (fin : F.Finite) (good : ∀ U ∈ F, IsOpen U ∧ U.Nonempty) :
    ∃ V ⊆ W, V.Finite ∧ V.Nonempty ∧ (∃ n, ¬ B k n (V ∩ C n)) ∧
      ∀ U ∈ F, ∃ p ∈ U, V ⊆ D p := by
  have thin : ∃ T ⊆ W, Positive J T ∧ ∀ U ∈ F, ∀ n, ∃ p ∈ U, T ∩ C n ⊆ D p := by
    induction F,fin using Set.Finite.induction_on with
    | empty => exact ⟨W,Subset.rfl,pos,fun _ hu => False.elim hu⟩
    | @insert U F _ _ ih =>
      obtain ⟨T,tw,pt,old⟩ := ih (fun V hv => good V (mem_insert_of_mem _ hv))
      obtain ⟨op,ne⟩ := good U (mem_insert _ _)
      obtain ⟨H,ht,ph,new⟩ := covered_block_traces h hj (rich U op ne T (tw.trans sub) pt)
      refine ⟨H,ht.trans tw,ph,fun V hv n => ?_⟩
      rcases mem_insert_iff.mp hv with rfl | prev
      · exact new n
      obtain ⟨p,hp,inc⟩ := old V prev n
      exact ⟨p,hp,(inter_subset_inter ht Subset.rfl).trans inc⟩
  obtain ⟨T,tw,pt,covered⟩ := thin
  -- The empty set need only pass the tests at some uniform level.
  obtain ⟨l,empty⟩ := (h.small ∅).mp J.empty_small
  obtain ⟨n,fail⟩ : ∃ n, ¬ B (max k l) n (T ∩ C n) := by
    by_contra! all
    exact pt ((h.small T).mpr ⟨max k l,all⟩)
  have ne : (T ∩ C n).Nonempty := by
    by_contra none
    apply fail
    apply h.mono (le_max_right k l)
    exact h.down (fun x hx => (none ⟨x,hx⟩).elim) (empty n)
  refine ⟨T ∩ C n,inter_subset_left.trans tw,(h.finite n).subset inter_subset_right,
    ne,⟨n,?_⟩,fun U hu => covered U hu n⟩
  intro pass
  exact fail (h.mono (le_max_left k l) (h.down (subset_inter Subset.rfl inter_subset_right) pass))

end InfinitaryCombinatorics.MADTheory
