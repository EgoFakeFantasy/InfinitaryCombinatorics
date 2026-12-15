import InfinitaryCombinatorics.MAD.BlockSplitting

/-! A sequence of length s splitting every positive set modulo any
AD ideal. Below b a bounded choice of points suffices. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A B : Set (Set ℕ)} {s : Set ℕ}

abbrev SIndex := R0.splittingNumber.ord.ToType

def PosSplit (A : Set (Set ℕ)) (s t : Set ℕ) :=
  ¬ InIdeal A (s ∩ t) ∧ ¬ InIdeal A (s \ t)

def PositiveSplitters (S : Set (Set ℕ)) :=
  ∀ A, ADFamily A → ∀ s, ¬ InIdeal A s → ∃ t ∈ S, PosSplit A s t

private theorem choose_test (ha : ADFamily A) (hs : ¬ InIdeal A s) :
    (∃ b ⊆ s, b.Infinite ∧ b ∈ Orthogonal A) ∨ (traces A s).Infinite := by
  by_cases h : (traces A s).Infinite
  · exact Or.inr h
  · exact Or.inl (escape_of_small_traces ha hs
      ((le_aleph0_iff_set_countable.mpr (not_infinite.mp h).countable).trans_lt
        (aleph0_lt_boundingNumber.trans_le boundingNumber_le_almostDisjointnessNumber)))

theorem split_orthogonal {b t : Set ℕ} (hb : b ⊆ s) (ho : b ∈ Orthogonal A)
    (h : R0.Splits t b) : PosSplit A s t := by
  have pos (x : Set ℕ) (hx : x ⊆ b) (hi : x.Infinite) : ¬ InIdeal A x :=
    orthogonal_positive hi (fun a ha => (ho _ ha).subset (inter_subset_inter_left _ hx))
  exact ⟨fun he => pos _ inter_subset_left h.1 (he.mono (inter_subset_inter_left _ hb)),
    fun he => pos _ diff_subset h.2 (he.mono (diff_subset_diff_left hb))⟩

theorem positive_of_omega {S} (h : OmegaSplitting S) : PositiveSplitters S := by
  intro A ha s hs
  rcases choose_test ha hs with ⟨b,hb,hi,ho⟩ | hi
  · obtain ⟨t,ht,he⟩ := h.splitting _ hi
    exact ⟨t,ht,split_orthogonal hb ho he⟩
  let e := hi.natEmbedding (traces A s)
  let f (n : ℕ) := (e n).val
  have hin : (range f).Infinite :=
    infinite_range_of_injective (Subtype.val_injective.comp e.injective)
  obtain ⟨t,ht,he⟩ := h (fun n => s ∩ f n) (fun n => (e n).property.2)
  refine ⟨t,ht,fun hj => hin ((ideal_traces_finite ha hj).subset ?_),
    fun hj => hin ((ideal_traces_finite ha hj).subset ?_)⟩
  · rintro _ ⟨n,rfl⟩
    refine ⟨(e n).property.1,?_⟩
    apply (he n).1.mono
    exact fun _ h' => ⟨⟨h'.1.1,h'.2⟩,h'.1.2⟩
  · rintro _ ⟨n,rfl⟩
    refine ⟨(e n).property.1,?_⟩
    apply (he n).2.mono
    exact fun _ h' => ⟨⟨h'.1.1,h'.2⟩,h'.1.2⟩

theorem positive_of_small {S} (h : R0.Splitting S) (hc : #S < boundingNumber) :
    PositiveSplitters S := by
  classical
  intro A ha s hs
  rcases choose_test ha hs with ⟨b,hb,hi,ho⟩ | hi
  · obtain ⟨t,ht,he⟩ := h _ hi
    exact ⟨t,ht,split_orthogonal hb ho he⟩
  by_contra hn
  let e := hi.natEmbedding (traces A s)
  have chooseSide (t : S) : ∃ y, InIdeal A y ∧ (y = s ∩ t.val ∨ y = s \ t.val) := by
    by_cases hm : InIdeal A (s ∩ t.val)
    · exact ⟨_,hm,Or.inl rfl⟩
    exact ⟨_,not_not.mp (fun he => hn ⟨_,t.property,hm,he⟩),Or.inr rfl⟩
  choose Y hY hside using chooseSide
  have cut (t : S) (n : ℕ) : ∃ m, ((e n).val ∩ Y t).Finite →
      ∀ x ∈ (e n).val ∩ Y t, x ≤ m := by
    by_cases he : ((e n).val ∩ Y t).Finite
    · obtain ⟨m,hm⟩ := he.bddAbove
      exact ⟨m,fun _ _ hx => hm hx⟩
    exact ⟨0,fun h' => (he h').elim⟩
  choose d hd using cut
  obtain ⟨g,hg⟩ := bounding_of_card_lt hc d
  choose x hx hl using fun n => infinite_tail_point (e n).property.2 (g n+n+1)
  have hx' : range x ⊆ s := by rintro _ ⟨n,rfl⟩; exact (hx n).1
  have inf : (range x).Infinite := by
    intro hf
    obtain ⟨n,hb⟩ := hf.bddAbove
    have := hb (mem_range_self n)
    have := hl n
    omega
  obtain ⟨t,ht,he⟩ := h _ inf
  let u : S := ⟨t,ht⟩
  have hit : (range x ∩ Y u).Infinite := by
    rcases hside u with eq | eq <;> rw [eq]
    · apply he.1.mono
      exact fun _ hx => ⟨hx.1,hx' hx.1,hx.2⟩
    · apply he.2.mono
      exact fun _ hx => ⟨hx.1,hx' hx.1,hx.2⟩
  obtain ⟨N,hN⟩ := hg u
  let f (n : ℕ) := (e n).val
  have hin : Function.Injective f := Subtype.val_injective.comp e.injective
  apply hit
  apply (((finite_lt_nat N).union ((ideal_traces_finite ha (hY u)).preimage hin.injOn)).image x).subset
  rintro _ ⟨⟨n,rfl⟩,hxn⟩
  refine ⟨n,or_iff_not_imp_left.mpr (fun hne => ?_),rfl⟩
  refine ⟨(e n).property.1,fun hf => ?_⟩
  rw [inter_comm] at hf
  have h1 := hd u n hf _ ⟨(hx n).2,hxn⟩
  have h2 := hN n (le_of_not_gt hne)
  have h3 := hl n
  omega

theorem positive_splitters : ∃ X : SIndex → Set ℕ, PositiveSplitters (range X) := by
  classical
  have ex : ∃ S, PositiveSplitters S ∧ #S = R0.splittingNumber := by
    rcases lt_or_ge R0.splittingNumber boundingNumber with h | h
    · obtain ⟨S,hs,he⟩ := R0.exists_minimal_splitting
      exact ⟨S,positive_of_small hs (he.trans_lt h),he⟩
    obtain ⟨S,hs,he⟩ := exists_minimum_omegaSplitting
    exact ⟨S,positive_of_omega hs,he.trans (le_antisymm
      (omegaSplitting_le_max.trans (max_le h le_rfl)) splittingNumber_le_omegaSplittingNumber)⟩
  obtain ⟨S,hs,he⟩ := ex
  have eq : #SIndex = #S := (mk_ord_toType _).trans he.symm
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  refine ⟨fun i => (e i).val,?_⟩
  rwa [show range (fun i => (e i).val) = S by
    ext t
    constructor
    · rintro ⟨i,rfl⟩; exact (e i).property
    · intro h
      obtain ⟨i,hi⟩ := e.surjective ⟨t,h⟩
      exact ⟨i,congrArg Subtype.val hi⟩]

end InfinitaryCombinatorics.MADTheory
