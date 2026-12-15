import InfinitaryCombinatorics.MAD.VietorisFI
import InfinitaryCombinatorics.MAD.Simultaneous

/-! The shared recursion for positive block requests.  A scheduled
(C,P) keeps its *own* thinning, computed from its own predecessors. A later
stage pays every still-positive request specified by a finite subfamily of
its past. The cost is < c even at a singular continuum. -/
namespace InfinitaryCombinatorics.MADTheory.BlockExtension
open Set Cardinal Invariants

abbrev Task := FinSequence ℕ × Set ℕ
abbrev Selector := FinSequence ℕ → Set (Set ℕ) → Set ℕ
variable {A D : Set (Set ℕ)} {f : CIndex → Set ℕ}

/-- Old members just before a stage, including all of the seed. -/
noncomputable def before (A : Set (Set ℕ)) (f : CIndex → Set ℕ) (i : CIndex) :=
  A ∪ f '' Iio i

/-- Indices in the chosen thinning that simultaneously see every member of F. -/
def rows (C : FinSequence ℕ) (I : Set ℕ) (F : Set (Set ℕ)) :=
  {n ∈ I | ∀ a ∈ F, n ∈ R0.trace C a}

def request (t : Task) (I : Set ℕ) (F : Set (Set ℕ)) :=
  blockUnion t.1 (rows t.1 I F) \ t.2

/-- One enumeration serves both block tests and maximality. -/
theorem schedule : ∃ q : CIndex → Task, Function.Surjective q := by
  let c : FinSequence ℕ := ⟨fun n => {n},finite_singleton,singleton_nonempty,
    fun _ _ ne => disjoint_singleton.mpr ne⟩
  letI : Nonempty Task := ⟨c,∅⟩
  have hi : Function.Injective (fun t : FinSequence ℕ => t.block) := by
    rintro ⟨f,h1,h2,h3⟩ ⟨g,k1,k2,k3⟩ h
    change f = g at h
    subst g
    rfl
  apply continuum_schedule
  have h : #(FinSequence ℕ) ≤ 𝔠 := (mk_le_of_injective hi).trans_eq (by
    simp only [mk_arrow,mk_set,mk_nat,lift_id,two_power_aleph0,continuum_power_aleph0])
  simp only [Task,mk_prod,lift_id,mk_set,mk_nat,two_power_aleph0]
  exact (mul_le_mul' h le_rfl).trans_eq (mul_eq_self aleph0_lt_continuum.le)

theorem before_card (hc : #A < 𝔠) (f : CIndex → Set ℕ) (i : CIndex) :
    #(before A f i) < 𝔠 := by
  have hi : #(Iio i) < 𝔠 := lt_ord.mp (Ordinal.typein_lt_self i)
  exact (mk_union_le _ _).trans_lt
    (add_lt_of_lt aleph0_lt_continuum.le hc (mk_image_le.trans_lt hi))

theorem before_subset (A : Set (Set ℕ)) (f : CIndex → Set ℕ) (i : CIndex) :
    before A f i ⊆ A ∪ range f :=
  union_subset_union_right _ (image_subset_range _ _)

private theorem choose_against (h : almostDisjointSeparationNumber = 𝔠)
    (i : CIndex) (q : CIndex → Task) (M : Iic i → Set ℕ)
    (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B) (hc : #B < 𝔠) :
    ∃ b : Set ℕ, b.Infinite ∧ b ∈ Orthogonal B ∧
      (¬ InIdeal B (q i).2 → ((q i).2 ∩ b).Infinite) ∧
      ∀ j : Iic i, ∀ F ⊆ B, F.Finite →
        ¬ InIdeal B (request (q j) (M j) F) → (request (q j) (M j) F ∩ b).Infinite := by
  classical
  let T := Unit ⊕ (Iic i × Finset B)
  let X : T → Set ℕ := Sum.elim (fun _ => (q i).2)
    (fun t => request (q t.1) (M t.1) (Subtype.val '' (t.2 : Set B)))
  have hi : #(Iic i) < 𝔠 := by
    rw [show Iic i = insert i (Iio i) by
      ext j; change j ≤ i ↔ j = i ∨ j < i; exact le_iff_eq_or_lt]
    exact mk_insert_le.trans_lt (add_lt_of_lt aleph0_lt_continuum.le
      (lt_ord.mp (Ordinal.typein_lt_self i)) (one_lt_aleph0.trans aleph0_lt_continuum))
  have sm : #T < almostDisjointSeparationNumber := by
    letI := hb.1.to_subtype
    simp only [T,mk_sum,mk_prod,lift_id,mk_unit,mk_finset_of_infinite,h]
    exact add_lt_of_lt aleph0_lt_continuum.le (one_lt_aleph0.trans aleph0_lt_continuum)
      (mul_lt_of_lt aleph0_lt_continuum.le hi hc)
  obtain ⟨b,hin,ho,hb'⟩ := extend_lt_ap hb (hc.trans_eq h.symm) sm X
  refine ⟨b,hin,ho,hb' (Sum.inl ()),fun j F hs hf => ?_⟩
  have hp := hf.preimage (Subtype.val_injective (p := (· ∈ B))).injOn
  have eq : Subtype.val '' (↑hp.toFinset : Set B) = F := by
    rw [hp.coe_toFinset]
    exact image_preimage_eq_of_subset (fun a ha => ⟨⟨a,hs ha⟩,rfl⟩)
  simpa only [X,Sum.elim_inr,eq] using hb' (Sum.inr (j,hp.toFinset))

/-- The request for j uses the thinning from j, not that of i. -/
structure Paid (m : Selector) (A : Set (Set ℕ)) (q : CIndex → Task)
    (f : CIndex → Set ℕ) (i : CIndex) : Prop where
  inf : (f i).Infinite
  orth : f i ∈ Orthogonal (before A f i)
  maximal : ¬ InIdeal (before A f i) (q i).2 → ((q i).2 ∩ f i).Infinite
  meets : ∀ j ≤ i, ∀ F ⊆ before A f i, F.Finite →
    ¬ InIdeal (before A f i) (request (q j) (m (q j).1 (before A f j)) F) →
    (request (q j) (m (q j).1 (before A f j)) F ∩ f i).Infinite

private theorem one_step (h : almostDisjointSeparationNumber = 𝔠)
    (i : CIndex) (q : CIndex → Task) (M : Iic i → Set ℕ) (B : Set (Set ℕ)) :
    ∃ b, R0.AlmostDisjoint B → #B < 𝔠 →
      b.Infinite ∧ b ∈ Orthogonal B ∧
      (¬ InIdeal B (q i).2 → ((q i).2 ∩ b).Infinite) ∧
      ∀ j : Iic i, ∀ F ⊆ B, F.Finite →
        ¬ InIdeal B (request (q j) (M j) F) → (request (q j) (M j) F ∩ b).Infinite := by
  by_cases he : R0.AlmostDisjoint B ∧ #B < 𝔠
  · obtain ⟨b,hb⟩ := choose_against h i q M B he.1 he.2
    exact ⟨b,fun _ _ => hb⟩
  · exact ⟨∅,fun hb hc => (he ⟨hb,hc⟩).elim⟩

/-- The recurrence fixes all requests at their original stages. -/
theorem recursion (h : almostDisjointSeparationNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) (m : Selector) (q : CIndex → Task) :
    ∃ f, ∀ i, Paid m A q f i := by
  classical
  let past (i : CIndex) (v : ∀ k, k < i → Set ℕ) (j : Iic i) :=
    A ∪ range fun k : Iio j.val => v k.val (lt_of_lt_of_le k.property j.property)
  let f : CIndex → Set ℕ := wellFounded_lt.fix fun i v =>
    (one_step h i q (fun j => m (q j).1 (past i v j)) (past i v ⟨i,mem_Iic.mpr le_rfl⟩)).choose
  have eq (i : CIndex) (j : Iic i) : past i (fun k _ => f k) j = before A f j := by
    rw [before,image_eq_range]
  have ok (i : CIndex) : ADFamily (insert (f i) (before A f i)) ∧ Paid m A q f i := by
    refine wellFounded_lt.induction (C := fun j => ADFamily (insert (f j) (before A f j)) ∧ Paid m A q f j) i ?_
    · intro i ih
      have had : R0.AlmostDisjoint (before A f i) :=
        ⟨ha.1.mono subset_union_left,
          ad_past f ha.2 (Iio i) (fun j hj => (ih j (mem_Iio.mp hj)).1)⟩
      have e : f i = (one_step h i q (fun j => m (q j).1 (before A f j))
          (before A f i)).choose := by
        have he : f i = (one_step h i q (fun j => m (q j).1 (past i (fun k _ => f k) j))
            (past i (fun k _ => f k) ⟨i,mem_Iic.mpr le_rfl⟩)).choose := WellFounded.fix_eq _ _ _
        simpa only [eq] using he
      have step := (one_step h i q (fun j => m (q j).1 (before A f j))
        (before A f i)).choose_spec had (before_card hc f i)
      rw [← e] at step
      obtain ⟨hin,ho,hmax,hit⟩ := step
      exact ⟨ad_insert_orthogonal had.2 hin ho,hin,ho,hmax,fun j hj => hit ⟨j,hj⟩⟩
  exact ⟨f,fun i => (ok i).2⟩

variable {m : Selector} {q : CIndex → Task}

theorem injective (paid : ∀ i, Paid m A q f i) : Function.Injective f := by
  have ne (i j) (h : i < j) : f i ≠ f j := by
    intro e
    have hf := (paid j).orth (f i) (Or.inr (mem_image_of_mem f h))
    rw [e,inter_self] at hf
    exact (paid j).inf hf
  intro i j he
  exact le_antisymm (le_of_not_gt (fun h => ne _ _ h he.symm))
    (le_of_not_gt fun h => ne _ _ h he)

/-- The same recursion yields a maximal family of the full continuum size. -/
theorem maximal (ha : R0.AlmostDisjoint A) (hq : Function.Surjective q)
    (paid : ∀ i, Paid m A q f i) :
    MAD (A ∪ range f) ∧ #↥(A ∪ range f) = 𝔠 := by
  have ad (i) : ADFamily (insert (f i) (before A f i)) := by
    refine wellFounded_lt.induction (C := fun j => ADFamily (insert (f j) (before A f j))) i ?_
    · intro i ih
      exact ad_insert_orthogonal (ad_past f ha.2 (Iio i) (fun j hj => ih j (mem_Iio.mp hj)))
        (paid i).inf (paid i).orth
  have had : ADFamily (A ∪ range f) := by
    simpa only [image_univ] using ad_past f ha.2 Set.univ (fun i _ => ad i)
  refine ⟨⟨⟨ha.1.mono subset_union_left,had⟩,fun X hi => ?_⟩,?_⟩
  · by_contra hn
    have ho : X ∈ Orthogonal (A ∪ range f) :=
      fun a h => not_infinite.mp (fun e => hn ⟨a,h,e⟩)
    let c : FinSequence ℕ := ⟨fun n => {n},finite_singleton,singleton_nonempty,
      fun _ _ ne => disjoint_singleton.mpr ne⟩
    obtain ⟨i,he⟩ := hq (c,X)
    have step := (paid i).maximal
    rw [he] at step
    exact hn ⟨_,Or.inr (mem_range_self i),
      step (fun h => orthogonal_positive hi ho (ideal_grow (before_subset _ _ i) h))⟩
  · refine le_antisymm ?_ ?_
    · simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le (A ∪ range f)
    · have eq : #(range f) = 𝔠 := (mk_range_eq f (injective paid)).trans (mk_ord_toType _)
      exact eq.symm.le.trans (mk_le_mk_of_subset subset_union_right)

/-- Latest new member of a finite set meeting the tail. -/
theorem last_member (hf : Function.Injective f) {F : Set (Set ℕ)} (hF : F.Finite)
    (sub : F ⊆ A ∪ range f) (hne : ¬ F ⊆ A) :
    ∃ i, f i ∈ F ∧ F \ {f i} ⊆ before A f i := by
  have ex : (f ⁻¹' F).Nonempty := by
    obtain ⟨a,ha,hn⟩ := not_subset.mp hne
    obtain ⟨i,rfl⟩ := (sub ha).resolve_left hn
    exact ⟨i,ha⟩
  obtain ⟨i,hi,hmax⟩ := (hF.preimage hf.injOn).exists_maximalFor id _ ex
  refine ⟨i,hi,?_⟩
  rintro a ⟨ha,hne'⟩
  rcases sub ha with h | ⟨j,rfl⟩
  · exact Or.inl h
  · refine Or.inr ⟨j,?_,rfl⟩
    exact lt_of_not_ge fun h => hne' (congrArg f (le_antisymm (hmax ha h) h))

end InfinitaryCombinatorics.MADTheory.BlockExtension
