import InfinitaryCombinatorics.Invariants.PseudoIntersection

/-! Towers and distributivity on the infinite subsets of ω modulo finite.
The recursion below may stop at a proper initial segment. Both cases
produce an actual well-ordered, strictly decreasing tower. -/
namespace InfinitaryCombinatorics.Invariants
open Set Cardinal

def DenseOpen (D : Set (Set ℕ)) : Prop :=
  (∀ x ∈ D, Set.Infinite x) ∧
  (∀ x ∈ D, ∀ y : Set ℕ, y.Infinite → AlmostSubset y x → y ∈ D) ∧
  ∀ x : Set ℕ, x.Infinite → ∃ y ∈ D, y ⊆ x

def DistributivityWitness (A : Set (Set (Set ℕ))) : Prop :=
  (∀ D ∈ A, DenseOpen D) ∧ ¬ ∃ x : Set ℕ, x.Infinite ∧ ∀ D ∈ A, x ∈ D

noncomputable def distributivityNumber := minimumSize DistributivityWitness

def TowerChain {I : Type} [LinearOrder I] (t : I → Set ℕ) : Prop :=
  (∀ i, (t i).Infinite) ∧
  ∀ i j, i < j → AlmostSubset (t j) (t i) ∧ ¬ AlmostSubset (t i) (t j)

def Tower (T : Set (Set ℕ)) : Prop :=
  (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (t : I → Set ℕ),
    TowerChain t ∧ range t = T) ∧ ¬ ∃ x, PseudoIntersection T x

noncomputable def towerNumber := minimumSize Tower

theorem Tower.pseudo {T} (ht : Tower T) : PseudoWitness T := by
  refine ⟨?_,ht.2⟩
  obtain ⟨I,l,w,t,h,rfl⟩ := ht.1
  intro F hF hf hne
  clear hne
  have lower : ∃ x : Set ℕ, x.Infinite ∧ (x = Set.univ ∨ x ∈ range t) ∧
      ∀ y ∈ F, AlmostSubset x y := by
    induction F, hf using Set.Finite.induction_on with
    | empty => exact ⟨_,infinite_univ,Or.inl rfl,by simp⟩
    | @insert a F _ _ ih =>
      obtain ⟨i,rfl⟩ := hF (mem_insert a F)
      obtain ⟨x,hx,hm,hs⟩ := ih (fun _ hy => hF (mem_insert_of_mem _ hy))
      by_cases he : AlmostSubset (t i) x
      · refine ⟨_,h.1 i,Or.inr (mem_range_self i),?_⟩
        exact forall_mem_insert.mpr ⟨.refl _,fun y hy => he.trans (hs y hy)⟩
      · rcases hm with rfl | ⟨j,rfl⟩
        · exact (he (almostSubset_of_subset (subset_univ _))).elim
        have hij : i < j := by
          rcases lt_trichotomy i j with e|e|e
          · exact e
          · exact (he (by rw [e]; exact .refl _)).elim
          · exact (he (h.2 j i e).1).elim
        exact ⟨_,hx,Or.inr (mem_range_self j),forall_mem_insert.mpr ⟨(h.2 i j hij).1,hs⟩⟩
  obtain ⟨x,hx,_,hs⟩ := lower
  apply AlmostSubset.infinite _ hx
  clear hF
  induction F, hf using Set.Finite.induction_on with
  | empty => simp [AlmostSubset]
  | @insert a F _ _ ih =>
    rw [biInter_insert]
    exact (hs a (mem_insert _ _)).inter (ih fun _ h' => hs _ (mem_insert_of_mem _ h'))

def decision (s : Set ℕ) := {x : Set ℕ | x.Infinite ∧ ¬ R0.Splits s x}

theorem decision_dense (s : Set ℕ) : DenseOpen (decision s) := by
  refine ⟨fun _ h => h.1,?_,?_⟩
  · intro x hx y hy h
    refine ⟨hy,fun hs => hx.2 ⟨?_,?_⟩⟩
    · apply (hs.1.sdiff h).mono
      exact fun _ e => ⟨by by_contra hn; exact e.2 ⟨e.1.1,hn⟩,e.1.2⟩
    · apply (hs.2.sdiff h).mono
      exact fun _ e => ⟨by by_contra hn; exact e.2 ⟨e.1.1,hn⟩,e.1.2⟩
  · intro x hx
    by_cases h : (x ∩ s).Infinite
    · exact ⟨x ∩ s,⟨h,fun hs => hs.2 (almostSubset_of_subset inter_subset_right)⟩,inter_subset_left⟩
    · exact ⟨x,⟨hx,fun hs => h hs.1⟩,Subset.rfl⟩

theorem splitting_distributivity {S} (h : R0.Splitting S) :
    DistributivityWitness (decision '' S) := by
  refine ⟨forall_mem_image.mpr (fun _ _ => decision_dense _),?_⟩
  rintro ⟨x,hx,hD⟩
  obtain ⟨s,hs,k⟩ := h x hx
  exact (hD _ (mem_image_of_mem _ hs)).2 k

theorem distributivity_le_splitting : distributivityNumber ≤ R0.splittingNumber := by
  obtain ⟨S,hs,e⟩ := R0.exists_minimal_splitting
  exact (minimumSize_le (splitting_distributivity hs)).trans (mk_image_le.trans_eq e)

theorem tower_of_dense {A} (ha : DistributivityWitness A) :
    ∃ T, Tower T ∧ #T ≤ #A := by
  classical
  let I := (#A).ord.ToType
  let e : I ≃ A := Classical.choice (Cardinal.eq.mp (mk_ord_toType _))
  let D (i : I) := (e i).val
  have hd (i) : DenseOpen (D i) := ha.1 _ (e i).property
  by_contra! hn
  have pseudo {J : Type} [LinearOrder J] [WellFoundedLT J] (hj : #J ≤ #A)
      (t : J → Set ℕ) (ht : TowerChain t) : ∃ x, PseudoIntersection (range t) x := by
    by_contra h
    exact (hn _ ⟨⟨J,‹_›,‹_›,t,ht,rfl⟩,h⟩).not_ge (mk_range_le.trans hj)
  have pick (i : I) (t : Iio i → Set ℕ) : ∃ y, TowerChain t →
      y ∈ D i ∧ ∀ j, AlmostSubset y (t j) ∧ ¬ AlmostSubset (t j) y := by
    by_cases ht : TowerChain t
    · obtain ⟨x,hx,hsub⟩ := pseudo ((mk_set_le _).trans_eq (mk_ord_toType _)) t ht
      obtain ⟨s,hs⟩ := exists_simultaneous_splitter (fun _ => x) (fun _ => hx)
      obtain ⟨y,hy,hyx⟩ := (hd i).2.2 _ (hs 0).1
      refine ⟨y,fun _ => ⟨hy,fun j => ?_⟩⟩
      have h := hsub _ (mem_range_self j)
      refine ⟨(almostSubset_of_subset (hyx.trans inter_subset_left)).trans h,fun h' => ?_⟩
      exact (hs 0).2 (h.trans (h'.trans (almostSubset_of_subset (hyx.trans inter_subset_right))))
    · exact ⟨∅,fun h => (ht h).elim⟩
  let f : I → Set ℕ := wellFounded_lt.fix fun i v =>
    (pick i (fun j => v j.val j.property)).choose
  have ok (i) : f i ∈ D i ∧ ∀ j, j < i → AlmostSubset (f i) (f j) ∧ ¬ AlmostSubset (f j) (f i) := by
    refine wellFounded_lt.induction (C := fun i => f i ∈ D i ∧ ∀ j, j < i →
      AlmostSubset (f i) (f j) ∧ ¬ AlmostSubset (f j) (f i)) i ?_
    intro i ih
    have eq : f i = (pick i (fun j => f j.val)).choose := WellFounded.fix_eq _ _ _
    have ht : TowerChain (fun j : Iio i => f j.val) :=
      ⟨fun j => (hd _).1 _ (ih j.val j.property).1,
        fun j k hjk => (ih k.val k.property).2 j.val hjk⟩
    have h := (pick i (fun j => f j.val)).choose_spec ht
    rw [← eq] at h
    exact ⟨h.1,fun j hij => h.2 ⟨j,hij⟩⟩
  have ht : TowerChain f := ⟨fun i => (hd _).1 _ (ok i).1,fun i j => (ok j).2 i⟩
  obtain ⟨x,hx,hsub⟩ := pseudo (mk_ord_toType _).le f ht
  apply ha.2
  refine ⟨x,hx,fun d hm => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨d,hm⟩
  have h : x ∈ D i := (hd i).2.1 _ (ok i).1 x hx (hsub _ (mem_range_self i))
  simpa only [D,hi] using h

theorem tower_bounds : pseudoIntersectionNumber ≤ towerNumber ∧
    towerNumber ≤ distributivityNumber := by
  obtain ⟨A,ha,e⟩ := minimumSize_attained ⟨_,splitting_distributivity R0.splitting_univ⟩
  obtain ⟨T,ht,hle⟩ := tower_of_dense ha
  obtain ⟨B,hb,hb'⟩ := minimumSize_attained ⟨_,ht⟩
  exact ⟨(minimumSize_le hb.pseudo).trans_eq hb',(minimumSize_le ht).trans (hle.trans_eq e)⟩

end InfinitaryCombinatorics.Invariants
