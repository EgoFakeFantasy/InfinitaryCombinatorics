import InfinitaryCombinatorics.MAD.KatetovDescent

/-!
# Reserving cells for incomparable refinements

Hrušák–García Ferreira, *Ordering MAD families a la Katětov*,
Proposition 2.5, pp. 1339–1340. Reserve both the new row and the old
row whose smallness will be used later. Old cells may already be split:
the payload then comes from a subrow, not from the whole old cell.
-/
namespace InfinitaryCombinatorics.MADTheory.KatetovCells
open Set Cardinal Invariants SetIdeal

structure Cell (A : Set (Set ℕ)) where
  row : Set ℕ
  mem : row ∈ A
  keep : Set ℕ
  parts : Set (Set ℕ)
  maximal : MaximalOn parts row

variable {A : Set (Set ℕ)} {ι : Type}

/-- Either the protected cell was already split, or it remains small
in the comparison family. Only the latter case needs a reservation. -/
def Secured (V : ι → Cell A) (b s : Set ℕ) : Prop :=
  ∀ U : Set (Set ℕ),
    (∀ i, ∀ p ∈ (V i).parts, InIdeal U p) →
    (b ∈ A → (∀ i, (V i).row ≠ b) → InIdeal U b) → InIdeal U s

theorem secure (ha : MAD A) (V : ι → Cell A) (f : ℕ → ℕ)
    {a : Set ℕ} (hi : a.Infinite) :
    ∃ b s, Secured V b s ∧ (f ⁻¹' s ∩ a).Infinite := by
  rcases (f '' a).finite_or_infinite with h | h
  · exact ⟨a,f '' a,fun U _ _ => inIdeal_of_finite U h,
      hi.mono fun _ m => ⟨mem_image_of_mem _ m,m⟩⟩
  obtain ⟨b,hb,hb'⟩ := ha.2 _ h
  have lift (s : Set ℕ) (hs : (f '' a ∩ s).Infinite) : (f ⁻¹' s ∩ a).Infinite := by
    apply Infinite.of_image f
    rw [inter_comm,image_inter_preimage]
    exact hs
  by_cases h : ∃ i, (V i).row = b
  · obtain ⟨i,rfl⟩ := h
    obtain ⟨s,hs,hit⟩ := (V i).maximal.2.2 _ inter_subset_right hb'
    refine ⟨(V i).row,s,fun _ H _ => H i s hs,lift s ?_⟩
    apply hit.mono
    exact fun _ m => ⟨m.1.1,m.2⟩
  push Not at h
  exact ⟨b,b,fun _ _ ok => ok hb h,lift b hb'⟩

def Step (V : ι → Cell A) (f : ℕ → ℕ) (c : Cell A) : Prop :=
  (∀ i, c.row ≠ (V i).row ∧ c.row ≠ (V i).keep) ∧
  ∃ s, Secured V c.keep s ∧ ∀ U, ADFamily U → c.parts ⊆ U → ¬ InIdeal U (f ⁻¹' s)

theorem step (ha : MAD A) (card : #A = 𝔠) (V : ι → Cell A) (sm : #ι < 𝔠)
    (f : ℕ → ℕ) : ∃ c, Step V f c := by
  let L := range (fun i => (V i).row) ∪ range (fun i => (V i).keep)
  have lt : #L < 𝔠 := (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum
    (mk_range_le.trans_lt sm) (mk_range_le.trans_lt sm))
  obtain ⟨a,ma,na⟩ : ∃ a ∈ A, a ∉ L := by
    by_contra! h
    exact lt.not_ge (card.ge.trans (mk_le_mk_of_subset fun a m => h a m))
  obtain ⟨b,s,hs,hit⟩ := secure ha V f (ha.1.2.1 a ma)
  obtain ⟨P,hp,_,kill⟩ := KatetovSum.thick_on hit
  refine ⟨⟨a,ma,b,P,hp⟩,fun i => ⟨?_,?_⟩,s,hs,kill⟩
  · exact fun e => na (Or.inl ⟨i,e.symm⟩)
  exact fun e => na (Or.inr ⟨i,e.symm⟩)

def Earlier (F : CIndex → Cell A) (i : CIndex) (j : Iio i) := F j.val

/-- No prior row or protector is used as a new cell, even at singular 𝔠. -/
theorem recursion (ha : MAD A) (card : #A = 𝔠) (g : CIndex → ℕ → ℕ) :
    ∃ F : CIndex → Cell A, ∀ i, Step (Earlier F i) (g i) (F i) := by
  classical
  have choose (i : CIndex) (V : ∀ j : CIndex, j < i → Cell A) :
      ∃ c, Step (fun j : Iio i => V j.val j.property) (g i) c :=
    step ha card _ (lt_ord.mp (Ordinal.typein_lt_self i)) _
  let F : CIndex → Cell A := wellFounded_lt.fix fun i v => (choose i v).choose
  refine ⟨F,fun i => ?_⟩
  have e : F i = (choose i (fun k _ => F k)).choose := WellFounded.fix_eq _ _ _
  rw [e]
  exact (choose i (fun k _ => F k)).choose_spec

end InfinitaryCombinatorics.MADTheory.KatetovCells
