import InfinitaryCombinatorics.MAD.WeakColumns

/-! Continuum-long bookkeeping for countable labelled batches.
No regularity of the continuum and no forcing axiom are used. -/
namespace InfinitaryCombinatorics.MADTheory.WeakTower
open Set Cardinal Invariants

variable {X : SIndex → Set ℕ} {D : Set (Set ℕ)} {M N : Set (Batch X)}

def skip (X : SIndex → Set ℕ) : Batch X :=
  ⟨∅,countable_empty,∅,countable_empty,fun _ h => h.elim⟩

theorem family_mono (h : M ⊆ N) : family D M ⊆ family D N := by
  rintro a (ha | ha)
  · exact Or.inl ha
  obtain ⟨p,hp,he⟩ := mem_iUnion₂.mp ha
  exact Or.inr (mem_iUnion₂.mpr ⟨p,h hp,he⟩)

theorem family_insert (p : Batch X) :
    family D (insert p M) = p.members ∪ family D M := by
  simp only [family,biUnion_insert,union_left_comm D p.members]

theorem separate_insert (h : Separate M) {p : Batch X} (hd : Disjoint p.keys (labels M)) :
    Separate (insert p M) := by
  have dis (q) (hq : q ∈ M) : Disjoint p.keys q.keys :=
    hd.mono_right (fun _ hl => mem_iUnion₂.mpr ⟨q,hq,hl⟩)
  intro a ha b hb hne
  rcases mem_insert_iff.mp ha with rfl | ha'
  · exact dis b ((mem_insert_iff.mp hb).resolve_left hne.symm)
  rcases mem_insert_iff.mp hb with rfl | hb'
  · exact (dis a ha').symm
  exact h ha' hb' hne

def Extends (D : Set (Set ℕ)) (M : Set (Batch X)) (p : Batch X) : Prop :=
  ADFamily (family D (insert p M)) ∧ Separate (insert p M)

theorem Stage.skip {D : Set (Set ℕ)} (h : Stage D M) : Extends D M (WeakTower.skip X) := by
  refine ⟨?_,separate_insert h.sep (by simp [WeakTower.skip])⟩
  simpa only [family_insert,WeakTower.skip,empty_union] using h.ad

theorem accumulate {I : Type} [LinearOrder I] (f : I → Batch X) (ha : ADFamily D)
    (S : Set I) (h : ∀ i ∈ S, Extends D (f '' Iio i) (f i)) :
    ADFamily (family D (f '' S)) ∧ Separate (f '' S) := by
  let A (i) := family D (insert (f i) (f '' Iio i))
  have left (i) : D ⊆ A i := subset_union_left
  have here (i) : (f i).members ⊆ A i :=
    fun _ he => Or.inr (mem_iUnion₂.mpr ⟨_,mem_insert _ _,he⟩)
  have before (i j) (hij : i < j) : (f i).members ⊆ A j :=
    fun _ he => Or.inr (mem_iUnion₂.mpr ⟨_,Or.inr ⟨i,hij,rfl⟩,he⟩)
  have source (a) (hm : a ∈ family D (f '' S)) :
      a ∈ D ∨ ∃ i ∈ S, a ∈ (f i).members := by
    rcases hm with hd | hd
    · exact Or.inl hd
    obtain ⟨_,⟨i,hi,rfl⟩,he⟩ := mem_iUnion₂.mp hd
    exact Or.inr ⟨i,hi,he⟩
  refine ⟨⟨fun a hm => ?_,fun a hm b hn he => ?_⟩,?_⟩
  · rcases source _ hm with hd | ⟨i,hi,hi'⟩
    · exact ha.1 _ hd
    exact (h i hi).1.1 _ (here i hi')
  · rcases source _ hm with hx | ⟨i,hi,hx⟩ <;> rcases source _ hn with hy | ⟨j,hj,hy⟩
    · exact ha.2 _ hx _ hy he
    · exact (h j hj).1.2 _ (left j hx) _ (here j hy) he
    · exact (h i hi).1.2 _ (here i hx) _ (left i hy) he
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (h j hj).1.2 _ (before i j hij hx) _ (here j hy) he
    · exact (h i hi).1.2 _ (here i hx) _ (here i hy) he
    exact (h i hi).1.2 _ (here i hx) _ (before j i hji hy) he
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ ne
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (h j hj).2 (Or.inr ⟨i,hij,rfl⟩) (mem_insert _ _) ne
    · exact (ne rfl).elim
    exact (h i hi).2 (mem_insert _ _) (Or.inr ⟨j,hji,rfl⟩) ne

/-- Interleave arbitrary requirements whose witnesses survive further AD
extensions. Each stage has fewer than 𝔠 batches, including at singular 𝔠. -/
theorem run_inside {T : Type} [Nonempty T] (X : SIndex → Set ℕ)
    (ht : #T ≤ 𝔠) (P : T → Set (Set ℕ) → Prop)
    (ha : R0.AlmostDisjoint D) (hc : D.Countable) {pool : Set (Set ℕ)} (hd : D ⊆ pool)
    (step : ∀ t (M : Set (Batch X)), Stage D M →
      ∃ p, Extends D M p ∧ p.members ⊆ pool ∧ ∀ A, family D (insert p M) ⊆ A → P t A) :
    ∃ A, D ⊆ A ∧ A ⊆ pool ∧ R0.AlmostDisjoint A ∧ ∀ t, P t A := by
  classical
  obtain ⟨q,hq⟩ := continuum_schedule T ht
  have pick (i : CIndex) (M : Set (Batch X)) : ∃ p, Stage D M →
      Extends D M p ∧ p.members ⊆ pool ∧ ∀ A, family D (insert p M) ⊆ A → P (q i) A := by
    by_cases h : Stage D M
    · obtain ⟨p,hp⟩ := step (q i) M h
      exact ⟨p,fun _ => hp⟩
    exact ⟨skip X,fun he => (h he).elim⟩
  let f : CIndex → Batch X := wellFounded_lt.fix fun i v =>
    (pick i (range (fun j : Iio i => v j.val j.property))).choose
  let B (i : CIndex) := f '' Iio i
  let A := family D (f '' Set.univ)
  have ok (i : CIndex) : Extends D (B i) (f i) ∧ (f i).members ⊆ pool ∧ P (q i) A := by
    refine wellFounded_lt.induction (C := fun j => Extends D (B j) (f j) ∧ (f j).members ⊆ pool ∧ P (q j) A) i ?_
    intro i ih
    have e : f i = (pick i (B i)).choose := by
      have eq : f i = (pick i (range (fun j : Iio i => f j.val))).choose :=
        WellFounded.fix_eq _ _ _
      rw [show range (fun j : Iio i => f j.val) = f '' Iio i by
        ext x
        exact ⟨fun ⟨j,h⟩ => ⟨_,j.property,h⟩,fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩] at eq
      exact eq
    obtain ⟨had,sep⟩ := accumulate f ha.2 (Iio i) (fun j hj => (ih j hj).1)
    have hi : #(Iio i) < 𝔠 := lt_ord.mp (Ordinal.typein_lt_self i)
    have hb := (pick i (B i)).choose_spec ⟨hc,had,sep,mk_image_le.trans_lt hi⟩
    rw [← e] at hb
    exact ⟨hb.1,hb.2.1,hb.2.2 A (family_mono (insert_subset (mem_image_of_mem _ (mem_univ i))
      (image_mono (subset_univ _))))⟩
  have contained : A ⊆ pool := by
    rintro a (ha | ha)
    · exact hd ha
    obtain ⟨_,⟨i,_,rfl⟩,hm⟩ := mem_iUnion₂.mp ha
    exact (ok i).2.1 hm
  refine ⟨A,subset_union_left,contained,⟨ha.1.mono subset_union_left,
    (accumulate f ha.2 _ (fun i _ => (ok i).1)).1⟩,fun t => ?_⟩
  obtain ⟨i,rfl⟩ := hq t
  exact (ok i).2.2

/-- The unrestricted version uses the whole powerset as the pool. -/
theorem run {T : Type} [Nonempty T] (X : SIndex → Set ℕ)
    (ht : #T ≤ 𝔠) (P : T → Set (Set ℕ) → Prop)
    (ha : R0.AlmostDisjoint D) (hc : D.Countable)
    (step : ∀ t (M : Set (Batch X)), Stage D M →
      ∃ p, Extends D M p ∧ ∀ A, family D (insert p M) ⊆ A → P t A) :
    ∃ A, D ⊆ A ∧ R0.AlmostDisjoint A ∧ ∀ t, P t A := by
  obtain ⟨A,hA,_,ad,h⟩ := run_inside X ht P ha hc (subset_univ D) (fun t M st => by
    obtain ⟨p,he,ok⟩ := step t M st
    exact ⟨p,he,subset_univ _,ok⟩)
  exact ⟨A,hA,ad,h⟩

end InfinitaryCombinatorics.MADTheory.WeakTower
