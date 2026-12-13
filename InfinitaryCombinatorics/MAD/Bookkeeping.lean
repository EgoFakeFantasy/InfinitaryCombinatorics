import InfinitaryCombinatorics.MAD.Escape

/-! Continuum-length bookkeeping with persistent requirements. At every
stage even for singular continuum the whole past has size below c. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A B : Set (Set ℕ)} {s : Set ℕ}

abbrev CIndex := (𝔠 : Cardinal.{0}).ord.ToType

theorem continuum_schedule (T : Type) [Nonempty T] (h : #T ≤ 𝔠) :
    ∃ q : CIndex → T, Function.Surjective q := by
  obtain ⟨e⟩ := (show Nonempty (T ↪ CIndex) from h.trans_eq (mk_ord_toType _).symm)
  exact ⟨Function.invFun e,Function.invFun_surjective e.injective⟩

theorem countable_seed : ∃ D : Set (Set ℕ), R0.AlmostDisjoint D ∧ D.Countable := by
  obtain ⟨M,hm,_⟩ := exists_minimum_mad_nat
  let f := hm.1.1.natEmbedding M
  let g (n : ℕ) := (f n).val
  have hi : Function.Injective g := fun _ _ h => f.injective (Subtype.ext h)
  exact ⟨range g,⟨infinite_range_of_injective hi,
    ADFamily.mono hm.1.2 (by rintro _ ⟨n,rfl⟩; exact (f n).property)⟩,countable_range _⟩

theorem pair_past {I : Type} [LinearOrder I] {R : Set ℕ → Set ℕ → Prop}
    (f : I → Set ℕ) (ha : A.Pairwise R) (S : Set I)
    (h : ∀ i ∈ S, (insert (f i) (A ∪ f '' Iio i)).Pairwise R) :
    (A ∪ f '' S).Pairwise R := by
  have sub (i) : A ⊆ insert (f i) (A ∪ f '' Iio i) :=
    subset_union_left.trans (subset_insert _ _)
  rintro x (hx | ⟨i,hi,rfl⟩) y (hy | ⟨j,hj,rfl⟩) ne
  · exact ha hx hy ne
  · exact h j hj (sub j hx) (mem_insert _ _) ne
  · exact h i hi (mem_insert _ _) (sub i hy) ne
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact h j hj (Or.inr (Or.inr ⟨i,hij,rfl⟩)) (mem_insert _ _) ne
    · exact (ne rfl).elim
    · exact h i hi (mem_insert _ _) (Or.inr (Or.inr ⟨j,hji,rfl⟩)) ne

theorem ad_past {I : Type} [LinearOrder I] (f : I → Set ℕ) (ha : ADFamily A)
    (S : Set I) (h : ∀ i ∈ S, ADFamily (insert (f i) (A ∪ f '' Iio i))) :
    ADFamily (A ∪ f '' S) := by
  refine ⟨?_,?_⟩
  · rintro _ (hx | ⟨i,hi,rfl⟩)
    · exact ha.1 _ hx
    · exact (h i hi).1 _ (mem_insert _ _)
  · have hp := pair_past (A := A) (R := fun a b => (a ∩ b).Finite) f
      (fun _ hx _ hy ne => ha.2 _ hx _ hy ne) S
      (fun i hi _ hx _ hy ne => (h i hi).2 _ hx _ hy ne)
    exact fun _ hx _ hy ne => hp hx hy ne

theorem run_ad_pair {T : Type} [Nonempty T] (ht : #T ≤ 𝔠)
    (P : T → Set (Set ℕ) → Prop) (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠)
    (R : Set ℕ → Set ℕ → Prop) (hr : A.Pairwise R)
    (step : ∀ t B, R0.AlmostDisjoint B → B.Pairwise R → #B < 𝔠 →
      ∃ b, (ADFamily (insert b B) ∧ (insert b B).Pairwise R) ∧ ∀ D, insert b B ⊆ D → P t D) :
    ∃ D, A ⊆ D ∧ R0.AlmostDisjoint D ∧ D.Pairwise R ∧ ∀ t, P t D := by
  classical
  obtain ⟨q,hq⟩ := continuum_schedule T ht
  have pick (i : CIndex) (B : Set (Set ℕ)) : ∃ b, R0.AlmostDisjoint B → B.Pairwise R → #B < 𝔠 →
      (ADFamily (insert b B) ∧ (insert b B).Pairwise R) ∧ ∀ D, insert b B ⊆ D → P (q i) D := by
    by_cases h : R0.AlmostDisjoint B ∧ B.Pairwise R ∧ #B < 𝔠
    · obtain ⟨b,hb⟩ := step (q i) B h.1 h.2.1 h.2.2
      exact ⟨b,fun _ _ _ => hb⟩
    · exact ⟨∅,fun h' r hc' => (h ⟨h',r,hc'⟩).elim⟩
  let f : CIndex → Set ℕ := wellFounded_lt.fix fun i v =>
    (pick i (A ∪ range (fun j : Iio i => v j.val j.property))).choose
  let B (i : CIndex) := A ∪ f '' Iio i
  let D := A ∪ f '' Set.univ
  have ok (i : CIndex) : (ADFamily (insert (f i) (B i)) ∧ (insert (f i) (B i)).Pairwise R) ∧ P (q i) D := by
    refine wellFounded_lt.induction (C := fun j => (ADFamily (insert (f j) (B j)) ∧ (insert (f j) (B j)).Pairwise R) ∧ P (q j) D) i ?_
    intro i ih
    have e : f i = (pick i (B i)).choose := by
      have eq : f i = (pick i (A ∪ range (fun j : Iio i => f j.val))).choose :=
        WellFounded.fix_eq _ _ _
      rw [show range (fun j : Iio i => f j.val) = f '' Iio i by
        ext x
        exact ⟨fun ⟨j,h⟩ => ⟨_,j.property,h⟩,fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩] at eq
      exact eq
    have had : R0.AlmostDisjoint (B i) := ⟨ha.1.mono subset_union_left,
      ad_past f ha.2 (Iio i) (fun j hj => (ih j hj).1.1)⟩
    have rel : (B i).Pairwise R := pair_past f hr (Iio i) (fun j hj => (ih j hj).1.2)
    have hi : #(Iio i) < 𝔠 := lt_ord.mp (Ordinal.typein_lt_self i)
    have sm : #(B i) < 𝔠 := (mk_union_le _ _).trans_lt
      (add_lt_of_lt aleph0_lt_continuum.le hc (mk_image_le.trans_lt hi))
    have hb := (pick i (B i)).choose_spec had rel sm
    rw [← e] at hb
    exact ⟨hb.1,hb.2 _ (insert_subset (Or.inr (mem_image_of_mem _ (mem_univ i)))
      (union_subset_union_right _ (image_mono (subset_univ _))))⟩
  refine ⟨D,subset_union_left,⟨ha.1.mono subset_union_left,
    ad_past f ha.2 _ (fun i _ => (ok i).1.1)⟩,
    pair_past f hr _ (fun i _ => (ok i).1.2),fun t => ?_⟩
  obtain ⟨i,rfl⟩ := hq t
  exact (ok i).2

theorem run_ad {T : Type} [Nonempty T] (ht : #T ≤ 𝔠)
    (P : T → Set (Set ℕ) → Prop) (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠)
    (step : ∀ t B, R0.AlmostDisjoint B → #B < 𝔠 →
      ∃ b, ADFamily (insert b B) ∧ ∀ D, insert b B ⊆ D → P t D) :
    ∃ D, A ⊆ D ∧ R0.AlmostDisjoint D ∧ ∀ t, P t D := by
  have step' (t) (B) (hb : R0.AlmostDisjoint B) (_ : B.Pairwise (fun _ _ => True))
      (hc' : #B < 𝔠) : ∃ b, (ADFamily (insert b B) ∧
        (insert b B).Pairwise (fun _ _ => True)) ∧ ∀ D, insert b B ⊆ D → P t D := by
    obtain ⟨b,hb',hp⟩ := step t B hb hc'
    exact ⟨b,⟨hb',fun _ _ _ _ _ => trivial⟩,hp⟩
  obtain ⟨D,hD,hd,_,hp⟩ := run_ad_pair ht P ha hc (fun _ _ => True)
    (fun _ _ _ _ _ => trivial) step'
  exact ⟨D,hD,hd,hp⟩

end InfinitaryCombinatorics.MADTheory
