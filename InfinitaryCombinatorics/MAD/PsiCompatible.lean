import InfinitaryCombinatorics.MAD.PsiSeparator

/-!
# Adding a compatible separator

The finite-cell check in Lemmas 7.3–7.5. Reducing the new cells
to old cells and their two cuts covers repeated separators and
empty intersections as well.
-/

namespace InfinitaryCombinatorics.MADTheory.PsiRepair

open Set

variable {A : Set (Set ℕ)} {P : Set Pair} {s t D C : Set ℕ}

def Cut (P : Set Pair) (D t : Set ℕ) : Prop :=
  t = ∅ ∨ ∃ s, Cell P s ∧ (t = s ∨ t = s ∩ D ∨ t = s ∩ Dᶜ)

theorem Cut.old (h : Cut P D t) (old : ∀ u, Cell P u → Cell P (u ∩ s)) :
    Cut P D (t ∩ s) := by
  rcases h with rfl | ⟨u,c,rfl|rfl|rfl⟩
  · exact Or.inl (empty_inter _)
  · exact Or.inr ⟨_,old _ c,Or.inl rfl⟩
  · exact Or.inr ⟨_,old u c,Or.inr (Or.inl (by ext x; exact ⟨fun m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩,fun m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩⟩))⟩
  · exact Or.inr ⟨_,old u c,Or.inr (Or.inr (by ext x; exact ⟨fun m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩,fun m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩⟩))⟩

theorem Cut.both (h : Cut P D t) : Cut P D (t ∩ D) ∧ Cut P D (t ∩ Dᶜ) := by
  rcases h with rfl | ⟨u,c,rfl|rfl|rfl⟩
  · exact ⟨Or.inl (empty_inter _),Or.inl (empty_inter _)⟩
  · exact ⟨Or.inr ⟨_,c,Or.inr (Or.inl rfl)⟩,Or.inr ⟨_,c,Or.inr (Or.inr rfl)⟩⟩
  · exact ⟨Or.inr ⟨u,c,Or.inr (Or.inl (by simp [inter_assoc]))⟩,
      Or.inl (by ext x; exact ⟨fun m => (m.2 m.1.2).elim,fun m => m.elim⟩)⟩
  · exact ⟨Or.inl (by ext x; exact ⟨fun m => (m.1.2 m.2).elim,fun m => m.elim⟩),Or.inr ⟨u,c,Or.inr (Or.inr (by simp [inter_assoc]))⟩⟩

theorem cut_cell (h : Cell (insert (C,D) P) t) : Cut P D t := by
  induction h with
  | all => exact Or.inr ⟨_,.all,Or.inl rfl⟩
  | yes _ m ih =>
    rcases mem_insert_iff.mp m with rfl|m
    · exact ih.both.1
    exact ih.old fun _ u => u.yes m
  | no _ m ih =>
    rcases mem_insert_iff.mp m with rfl|m
    · exact ih.both.2
    exact ih.old fun _ u => u.no m

theorem System.extendSide (h : System A P) (repair : Repaired A P C) :
    ∃ D, C ⊆ D ∧ System A (insert (C,D) P) := by
  let B := traces A C
  let E := A \ B
  have sb : B ⊆ A := fun _ m => m.1
  have se : E ⊆ A := diff_subset
  have part : A = B ∪ E := by
    ext a
    exact ⟨fun ha => or_iff_not_imp_left.mpr fun n => ⟨ha,n⟩,fun m => m.elim (fun h => sb h) (fun h => se h)⟩
  have dis : Disjoint B E := disjoint_left.mpr fun _ m n => n.2 m
  have cb := h.ca.mono sb
  have ce := h.ca.mono se
  obtain ⟨D,sub,yes,no⟩ := separate (side_countable h.cp cb E) (side_countable h.cp ce B)
    (across_sides h.ad.2 h.good part dis) (test_orthogonal repair)
  have pos (a) (m : a ∈ B) : AlmostSubset a D := yes a (Or.inl m)
  have neg (a) (m : a ∈ E) : (D ∩ a).Finite := no a (Or.inl m)
  refine ⟨D,sub,h.ad,h.ca,h.cp.insert _,⟨?_,?_⟩,?_⟩
  · intro p mp
    rcases mem_insert_iff.mp mp with rfl|mp
    · exact sub
    exact h.tracks.1 p mp
  · intro a ma p mp
    rcases mem_insert_iff.mp mp with rfl|mp
    · exact ⟨fun hi => pos a ⟨ma,hi⟩,fun f => neg a ⟨ma,fun m => m.2 f⟩⟩
    exact h.tracks.2 a ma p mp
  · intro t ht ft
    rcases cut_cell ht with rfl | ⟨s,cs,rfl|rfl|rfl⟩
    · exact inIdeal_of_finite _ finite_empty
    · exact h.good _ cs ft
    · exact side_good sb cs pos no ft
    · refine side_good (D := Dᶜ) (E := B) se cs ?_ ?_ ft
      · intro a m
        exact (neg a m).subset fun _ hx => ⟨of_not_not hx.2,hx.1⟩
      · intro a m
        exact (yes a m).subset fun _ hx => ⟨hx.2,hx.1⟩

end InfinitaryCombinatorics.MADTheory.PsiRepair
