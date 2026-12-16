import InfinitaryCombinatorics.MAD.AnalyticRows

/-!
# A fixed ultrafilter obstruction to tightness on the standard grid

The grid and its positive rows are those of TightObstruction. The
additional requirement here concerns the whole projection of each
member, not merely the rows with infinite trace.
-/

namespace InfinitaryCombinatorics.MADTheory.TightGrid

open Set SetIdeal

variable {A : Set (Set ℕ)} {U : SetIdeal ℕ} {a : Set ℕ}

/-- The row containing the point. -/
def axis (k : ℕ) : ℕ := (Nat.unpair k).1

theorem axis_of_mem {n k : ℕ} (h : k ∈ row n) : axis k = n := by
  obtain ⟨i,rfl⟩ := h
  simp only [axis,Nat.unpair_pair]

theorem cells_ad : R0.AlmostDisjoint (range cell) := by
  have inj : Function.Injective cell := by
    intro p q h
    obtain ⟨x,hx⟩ := (cell_infinite p).nonempty
    exact cell_unique hx (h ▸ hx)
  refine ⟨infinite_range_of_injective inj,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact cell_infinite _
  · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ ne
    apply (finite_empty (α := ℕ)).subset
    exact fun _ h => (ne (congrArg cell (cell_unique h.1 h.2))).elim

def ThinRows (U : SetIdeal ℕ) (A : Set (Set ℕ)) : Prop :=
  ∀ a ∈ A, U.Small (· ∈ axis '' a)

theorem cells_thin (free : Admissible U) : ThinRows U (range cell) := by
  rintro _ ⟨p,rfl⟩
  apply U.subset_small (free.2 p.1)
  rintro _ ⟨k,h,rfl⟩
  exact axis_of_mem (cell_row p h)

theorem ThinRows.insert (h : ThinRows U A) (small : U.Small (· ∈ axis '' a)) :
    ThinRows U (insert a A) := by
  rintro s hs
  rcases mem_insert_iff.mp hs with rfl | m
  · exact small
  exact h s m

theorem ThinRows.ideal (h : ThinRows U A) (free : Admissible U) (ha : InIdeal A a) :
    U.Small (· ∈ axis '' a) := by
  obtain ⟨F,hF,sub,err⟩ := ha
  have all : U.Small (· ∈ (axis '' (⋃ b ∈ F, b))) := by
    clear err
    induction F,hF using Set.Finite.induction_on with
    | empty => simpa using U.empty_small
    | @insert b F _ _ ih =>
      rw [biUnion_insert,image_union]
      exact U.union_small (h b (sub (mem_insert _ _))) (ih ((subset_insert _ _).trans sub))
  refine U.subset_small (U.union_small all (free.finite_small (err.image axis))) ?_
  rintro _ ⟨k,hk,rfl⟩
  by_cases m : k ∈ ⋃ b ∈ F, b
  · exact .inl (mem_image_of_mem _ m)
  exact .inr (mem_image_of_mem _ (show k ∈ a \ ⋃ b ∈ F, b from ⟨hk,m⟩))

theorem ThinRows.missed (h : ThinRows U A) (free : Admissible U) (ha : InIdeal A a) :
    ∃ n, Disjoint (row n) a := by
  obtain ⟨n,hn⟩ : (axis '' a)ᶜ.Nonempty := by
    by_contra no
    exact free.1 (U.subset_small (h.ideal free ha) fun i _ => by_contra fun bad => no ⟨i,bad⟩)
  exact ⟨n,disjoint_left.mpr fun k l m => hn ⟨k,m,axis_of_mem l⟩⟩

theorem ThinRows.not_tight (h : ThinRows U A) (free : Admissible U)
    (sub : range cell ⊆ A) : ¬ Tight A := by
  intro t
  obtain ⟨b,hb,hit⟩ := t.2 row (positive t.1.2 sub)
  obtain ⟨i,miss⟩ := h.missed free hb
  obtain ⟨k,x,y⟩ := (hit i).nonempty
  exact disjoint_left.mp miss x y

theorem thin_iff_pairwise (inf : A.Infinite) :
    ThinRows U A ↔ A.Pairwise (fun a _ => U.Small (· ∈ axis '' a)) := by
  refine ⟨fun h a ha _ _ _ => h a ha,fun h a ha => ?_⟩
  obtain ⟨b,hb,ne⟩ := (inf.diff (finite_singleton a)).nonempty
  exact h ha hb fun e => ne e.symm

end InfinitaryCombinatorics.MADTheory.TightGrid
