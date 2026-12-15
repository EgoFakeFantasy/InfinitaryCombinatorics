import InfinitaryCombinatorics.MAD.FreshRoute

/-! A countable batch may share its labels internally. Between different
batches the labels must be disjoint. Every infinite subset of an old member
has an infinite part following one of its batch's labels. -/
namespace InfinitaryCombinatorics.MADTheory.WeakTower
open Set Cardinal Invariants SetIdeal

structure Batch (X : SIndex → Set ℕ) where
  members : Set (Set ℕ)
  count : members.Countable
  keys : Set Word
  small : keys.Countable
  marked : ∀ a ∈ members, ∀ y ⊆ a, y.Infinite →
    ∃ z ⊆ y, z.Infinite ∧ ∃ w ∈ keys, Follows X w z

variable {X : SIndex → Set ℕ} {D : Set (Set ℕ)} {M : Set (Batch X)}
  {s : Set ℕ} {w : Word}

def family (D : Set (Set ℕ)) (M : Set (Batch X)) := D ∪ ⋃ p ∈ M, p.members

def labels (M : Set (Batch X)) := ⋃ p ∈ M, p.keys

def Separate (M : Set (Batch X)) := M.Pairwise (fun p q => Disjoint p.keys q.keys)

structure Stage (D : Set (Set ℕ)) (M : Set (Batch X)) : Prop where
  seed : D.Countable
  ad : ADFamily (family D M)
  sep : Separate M
  size : #M < 𝔠

theorem labels_lt (h : #M < 𝔠) : #(labels M) < 𝔠 := by
  have eq : labels M = ⋃ p : M, p.val.keys := by
    ext l
    exact ⟨fun hl => by
      obtain ⟨p,hp,hpl⟩ := mem_iUnion₂.mp hl
      exact mem_iUnion.mpr ⟨⟨p,hp⟩,hpl⟩,fun hl => by
      obtain ⟨p,hp⟩ := mem_iUnion.mp hl
      exact mem_iUnion₂.mpr ⟨p.val,p.property,hp⟩⟩
  rw [eq]
  exact (union_bound (le_max_left _ _) (le_max_right _ _) _
    (fun p => (le_aleph0_iff_set_countable.mpr p.val.small).trans
      (le_max_left _ _))).trans_lt (max_lt aleph0_lt_continuum h)

/-- Only batches with a compatible label need explicit avoidance. -/
def short (D : Set (Set ℕ)) (M : Set (Batch X)) (w : Word) :=
  D ∪ ⋃ p ∈ {p ∈ M | ∃ l ∈ p.keys, Compatible l w}, p.members

theorem short_sub : short D M w ⊆ family D M := by
  rintro a (ha | ha)
  · exact Or.inl ha
  obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp ha
  exact Or.inr (mem_iUnion₂.mpr ⟨p,hp.1,h⟩)

theorem short_lt (st : Stage D M) (hw : Fresh (labels M) w) :
    #(short D M w) < R0.splittingNumber := by
  let T (i : Iio w.stop) :=
    {p ∈ M | ∃ l ∈ p.keys, Compatible l w ∧ l.stop = i.val}
  let C (i) := ⋃ p ∈ T i, p.members
  have cc (i) : (C i).Countable := by
    have sub : (T i).Subsingleton := by
      rintro p ⟨hp,l,hl,cl,el⟩ q ⟨hq,r,hr,cr,er⟩
      by_contra hn
      have he := same_at cl cr (hw _ (mem_iUnion₂.mpr ⟨p,hp,hl⟩) cl) (el.trans er.symm)
      exact disjoint_left.mp (st.sep hp hq hn) hl (he.symm ▸ hr)
    exact sub.finite.countable.biUnion (fun p _ => p.count)
  have sub : short D M w ⊆ D ∪ ⋃ i, C i := by
    rintro a (ha | ha)
    · exact Or.inl ha
    obtain ⟨p,⟨hp,l,hl,cl⟩,h⟩ := mem_iUnion₂.mp ha
    have ht := hw _ (mem_iUnion₂.mpr ⟨p,hp,hl⟩) cl
    exact Or.inr (mem_iUnion.mpr ⟨⟨l.stop,ht⟩,mem_iUnion₂.mpr ⟨p,⟨hp,l,hl,cl,rfl⟩,h⟩⟩)
  have hlt : #(Iio w.stop) < R0.splittingNumber := lt_ord.mp (Ordinal.typein_lt_self _)
  exact (mk_le_mk_of_subset sub).trans_lt ((mk_union_le _ _).trans_lt
    (add_lt_of_lt aleph0_lt_splittingNumber.le
      ((le_aleph0_iff_set_countable.mpr st.seed).trans_lt aleph0_lt_splittingNumber)
      ((union_bound (le_max_left _ _) (le_max_right _ _) C
        (fun i => (le_aleph0_iff_set_countable.mpr (cc i)).trans (le_max_left _ _))).trans_lt
          (max_lt aleph0_lt_splittingNumber hlt))))

theorem avoid_of_short (ho : s ∈ Orthogonal (short D M w))
    (follows : ∀ a ∈ family D M, (s ∩ a).Infinite → Follows X w (s ∩ a)) :
    s ∈ Orthogonal (family D M) := by
  rintro a (ha | ha)
  · exact ho a (Or.inl ha)
  obtain ⟨p,hp,hpa⟩ := mem_iUnion₂.mp ha
  apply not_infinite.mp
  intro hi
  obtain ⟨z,hz,zi,l,hl,hf⟩ := p.marked a hpa _ inter_subset_right hi
  have cl := hf.compatible ((follows a (Or.inr ha) hi).mono hz) zi
  exact hi (ho a (Or.inr (mem_iUnion₂.mpr ⟨p,⟨hp,l,hl,cl⟩,hpa⟩)))

/-- Single-column escape. A diagonal may lose a finite union of old
generators on *each* earlier coordinate. Charge these as well as the
short labels before applying the small-family escape theorem. -/
theorem tagged_escape (st : Stage D M) (hx : PositiveSplitters (range X))
    (hsa : R0.splittingNumber ≤ almostDisjointnessNumber)
    (hs : ¬ InIdeal (family D M) s) :
    ∃ y ⊆ s, y.Infinite ∧ y ∈ Orthogonal (family D M) ∧
      ∃ w, Follows X w y ∧ Fresh (labels M) w := by
  classical
  let A := family D M
  have sp (u) (hu : Positive (generatedIdeal A) u) :
      ∃ i, ∀ v, Positive (generatedIdeal A) (u ∩ side (X i) v) := by
    obtain ⟨_,⟨i,rfl⟩,hl,hr⟩ := hx A st.ad u hu
    exact ⟨i,by rintro (_|_); exact hr; exact hl⟩
  obtain ⟨w,Q,h0,hq,hp,small,hw⟩ := fresh_route (generatedIdeal A) (s := s)
    hs sp (labels_lt st.size)
  obtain ⟨E,he,hd⟩ := positive_diagonal st.ad hq hp
  have cover (i : Iio w.stop) : ∃ F : Set (Set ℕ), F.Finite ∧ F ⊆ A ∧
      AlmostSubset (E \ side (X i.val) (w.bit i.val)) (⋃ a ∈ F, a) := by
    obtain ⟨n,h⟩ := small _ i.property
    have hi : InIdeal A (Q n \ side (X i.val) (w.bit i.val)) := h
    apply ((inIdeal_of_finite A (hd n)).union hi).mono
    intro x hx'
    by_cases hm : x ∈ Q n
    · exact Or.inr ⟨hm,hx'.2⟩
    exact Or.inl ⟨hx'.1,hm⟩
  choose F hf hsub hc using cover
  let B := short D M w ∪ ⋃ i, F i
  have hlt : #(Iio w.stop) < R0.splittingNumber := lt_ord.mp (Ordinal.typein_lt_self _)
  have hB : #B < almostDisjointnessNumber := ((mk_union_le _ _).trans_lt
    (add_lt_of_lt aleph0_lt_splittingNumber.le (short_lt st hw)
      ((union_bound (le_max_left _ _) (le_max_right _ _) F (fun i =>
        (le_aleph0_iff_set_countable.mpr (hf i).countable).trans (le_max_left _ _))).trans_lt
        (max_lt aleph0_lt_splittingNumber hlt)))).trans_le hsa
  have sub : B ⊆ A := union_subset short_sub (iUnion_subset hsub)
  obtain ⟨b,hb,hi,ho⟩ := small_escape (st.ad.mono sub) (fun h => he (ideal_grow sub h)) hB
  have follow : Follows X w b := by
    intro i hi'
    let j : Iio w.stop := ⟨i,hi'⟩
    have h := orthogonal_generated_iff.mpr ho (E \ side (X i) (w.bit i))
      (show InIdeal B (E \ side (X i) (w.bit i)) from
        ⟨F j,hf j,(subset_iUnion F j).trans subset_union_right,hc j⟩)
    exact h.subset fun _ hv => ⟨hv.1,hb hv.1,hv.2⟩
  have old : b ∈ Orthogonal A := avoid_of_short (D := D) (M := M) (w := w)
    (fun a ha => ho a (Or.inl ha)) (fun _ _ _ => follow.mono inter_subset_left)
  have h := (almostSubset_of_subset hb).trans (hd 0)
  rw [h0] at h
  refine ⟨b ∩ s,inter_subset_right,(hi.diff h).mono ?_,
    fun a ha => (old a ha).subset (fun _ hx' => ⟨hx'.1.1,hx'.2⟩),w,
    follow.mono inter_subset_left,hw⟩
  exact fun _ hx' => ⟨hx'.1,not_not.mp (fun hn => hx'.2 ⟨hx'.1,hn⟩)⟩

end InfinitaryCombinatorics.MADTheory.WeakTower
