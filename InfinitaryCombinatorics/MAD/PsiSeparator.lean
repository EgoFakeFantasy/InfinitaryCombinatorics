import InfinitaryCombinatorics.MAD.PsiCells

/-!
# A separator for finite-cell remainders

The countable separation of Lemma 2.3 and the orthogonality in
Lemmas 7.3–7.4 of Corral Rojas–Rodrigues–Ronchim. Unlike a mere
partitioner, the separator here contains the entire test set.
-/

namespace InfinitaryCombinatorics.MADTheory.PsiRepair

open Set

variable {P : Set Pair} {A B E L R : Set (Set ℕ)} {s t C D : Set ℕ}

def Across (L R : Set (Set ℕ)) := ∀ a ∈ L, ∀ b ∈ R, (a ∩ b).Finite

theorem separate (cl : L.Countable) (cr : R.Countable) (h : Across L R)
    (ho : C ∈ Orthogonal R) :
    ∃ D, C ⊆ D ∧ (∀ a ∈ L, AlmostSubset a D) ∧ ∀ b ∈ R, (D ∩ b).Finite := by
  obtain ⟨u,hu⟩ := (cl.insert ∅).exists_eq_range (insert_nonempty _ _)
  obtain ⟨v,hv⟩ := (cr.insert ∅).exists_eq_range (insert_nonempty _ _)
  have cross (i j : ℕ) : (u i ∩ v j).Finite := by
    have hm : u i ∈ insert ∅ L := hu.symm ▸ mem_range_self i
    have hn : v j ∈ insert ∅ R := hv.symm ▸ mem_range_self j
    rcases mem_insert_iff.mp hm with e|m
    · simp [e]
    rcases mem_insert_iff.mp hn with e|n
    · simp [e]
    exact h _ m _ n
  let D := C ∪ ⋃ i, u i \ ⋃ j ∈ Iic i, v j
  refine ⟨D,subset_union_left,?_,?_⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := (show a ∈ range u by rw [← hu]; exact mem_insert_of_mem _ ha)
    apply ((finite_Iic i).biUnion (fun j _ => cross i j)).subset
    rintro x ⟨hx,bad⟩
    have mem : x ∈ ⋃ j ∈ Iic i, v j :=
      by_contra fun hn => bad (Or.inr (mem_iUnion.mpr ⟨i,hx,hn⟩))
    obtain ⟨j,l,hj⟩ := mem_iUnion₂.mp mem
    exact mem_iUnion₂.mpr ⟨j,l,hx,hj⟩
  intro b hb
  obtain ⟨j,rfl⟩ := (show b ∈ range v by rw [← hv]; exact mem_insert_of_mem _ hb)
  apply ((ho _ hb).union ((finite_Iio j).biUnion (fun i _ => cross i j))).subset
  rintro x ⟨hD,hx⟩
  rcases hD with m|m
  · exact Or.inl ⟨m,hx⟩
  obtain ⟨i,hi,n⟩ := mem_iUnion.mp m
  exact Or.inr (mem_iUnion₂.mpr ⟨i,mem_Iio.mpr (lt_of_not_ge (fun l =>
    n (mem_iUnion₂.mpr ⟨j,l,hx⟩))),hi,hx⟩)

/-- In every old cell with only finitely many opposed traces,
include the entire remainder among the separation requirements. -/
def side (P : Set Pair) (B E : Set (Set ℕ)) :=
  B ∪ (fun s => s \ ⋃₀ traces E s) '' {s | Cell P s ∧ (traces E s).Finite}

theorem side_countable (cp : P.Countable) (cb : B.Countable) (E : Set (Set ℕ)) :
    (side P B E).Countable :=
  cb.union (by apply Set.Countable.image; apply (cells_countable cp).mono; exact fun _ m => m.1)

theorem across_sides (ad : ADFamily A) (g : Good A P) (part : A = B ∪ E)
    (dis : Disjoint B E) : Across (side P B E) (side P E B) := by
  have sub : B ⊆ A := by rw [part]; exact subset_union_left
  have sub' : E ⊆ A := by rw [part]; exact subset_union_right
  rintro a (ma|⟨s,⟨cs,fs⟩,rfl⟩) b (mb|⟨t,⟨ct,ft⟩,rfl⟩)
  · exact ad.2 _ (sub ma) _ (sub' mb) fun e => disjoint_left.mp dis ma (e.symm ▸ mb)
  · rw [inter_comm]
    exact residual_orthogonal B t a ma
  · exact residual_orthogonal E s b mb
  have fin : (traces A (s ∩ t)).Finite := by
    apply (fs.union ft).subset
    rintro c ⟨hm,hi⟩
    rw [part] at hm
    rcases hm with m|m
    · exact Or.inr ⟨m,by apply hi.mono; exact fun _ hx => ⟨hx.1.2,hx.2⟩⟩
    exact Or.inl ⟨m,by apply hi.mono; exact fun _ hx => ⟨hx.1.1,hx.2⟩⟩
  have small := g _ (cs.inter ct) fin
  apply not_infinite.mp
  intro hi
  refine orthogonal_positive hi (A := A) ?_ (small.mono
    (fun _ hx => ⟨hx.1.1,hx.2.1⟩))
  intro c hm
  rw [part] at hm
  rcases hm with m|m
  · exact (residual_orthogonal B t c m).subset fun _ hx => ⟨hx.1.2,hx.2⟩
  exact (residual_orthogonal E s c m).subset fun _ hx => ⟨hx.1.1,hx.2⟩

def Repaired (A : Set (Set ℕ)) (P : Set Pair) (C : Set ℕ) :=
  ∀ s, Cell P s → (traces A (C ∩ s)).Finite → InIdeal A (C ∩ s)

theorem test_orthogonal (h : Repaired A P C) :
    C ∈ Orthogonal (side P (A \ traces A C) (traces A C)) := by
  rintro b (⟨m,n⟩|⟨s,⟨cs,fs⟩,rfl⟩)
  · exact not_infinite.mp fun hi => n ⟨m,hi⟩
  have sub : traces A (C ∩ s) ⊆ traces (traces A C) s :=
    fun _ hx => ⟨⟨hx.1,by apply hx.2.mono; exact fun _ hy => ⟨hy.1.1,hy.2⟩⟩,
      by apply hx.2.mono; exact fun _ hy => ⟨hy.1.2,hy.2⟩⟩
  apply (residual_finite (h _ cs (fs.subset sub))).subset
  exact fun _ hx => ⟨⟨hx.1,hx.2.1⟩,fun ⟨a,m,b⟩ => hx.2.2 ⟨a,sub m,b⟩⟩

theorem side_good (sub : B ⊆ A) (hs : Cell P s)
    (selects : ∀ a ∈ B, AlmostSubset a D)
    (miss : ∀ t ∈ side P E B, (D ∩ t).Finite)
    (fin : (traces A (s ∩ D)).Finite) : InIdeal A (s ∩ D) := by
  have fs : (traces B s).Finite := by
    apply fin.subset
    rintro a ⟨m,hi⟩
    refine ⟨sub m,(hi.diff (selects _ m)).mono ?_⟩
    exact fun _ hx => ⟨⟨hx.1.1,by_contra fun n => hx.2 ⟨hx.1.2,n⟩⟩,hx.1.2⟩
  have mr := miss _ (show s \ ⋃₀ traces B s ∈ side P E B from
    Or.inr ⟨s,⟨hs,fs⟩,rfl⟩)
  refine ⟨traces B s,fs,fun _ hx => sub hx.1,?_⟩
  rw [← sUnion_eq_biUnion]
  exact mr.subset fun _ hx => ⟨hx.1.2,hx.1.1,hx.2⟩

end InfinitaryCombinatorics.MADTheory.PsiRepair
