import InfinitaryCombinatorics.MAD.Bookkeeping

/-! Diagonalisation with b and positive-set bookkeeping with a. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A B : Set (Set ℕ)} {s : Set ℕ}

/-- Below b the orthogonal ideal is a P-ideal. -/
theorem diagonal_orthogonal (hb : #A < boundingNumber) (u : ℕ → Set ℕ)
    (hu : ∀ n, u n ∈ Orthogonal A) :
    ∃ b ⊆ (⋃ n, u n), b ∈ Orthogonal A ∧ ∀ n, AlmostSubset (u n) b := by
  have bounds (a : A) (n) : ∃ k, ∀ x ∈ u n ∩ a.val, x ≤ k :=
    (hu n _ a.property).bddAbove
  choose f hf using bounds
  obtain ⟨g,hg⟩ := bounding_of_card_lt hb f
  let b := ⋃ n, (u n \ Iic (g n))
  refine ⟨b,iUnion_mono (fun _ => diff_subset),?_,fun n => ?_⟩
  · intro a ha
    obtain ⟨N,hN⟩ := hg ⟨a,ha⟩
    apply ((finite_lt_nat N).biUnion (fun n _ => hu n a ha)).subset
    rintro x ⟨hx,hxa⟩
    obtain ⟨n,hn,he⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨n,lt_of_not_ge (fun h =>
      he ((hf ⟨a,ha⟩ n x ⟨hn,hxa⟩).trans (hN n h))),hn,hxa⟩
  · apply (finite_le_nat (g n)).subset
    exact fun x hx => show x ≤ g n from le_of_not_gt fun h =>
      hx.2 (mem_iUnion.mpr ⟨n,hx.1,h.not_ge⟩)

theorem simultaneous_escape (ha : ADFamily A) (hb : #A < boundingNumber)
    (s : ℕ → Set ℕ) (hs : ∀ n, ¬ InIdeal A (s n)) :
    ∃ b ⊆ (⋃ n, s n), b ∈ Orthogonal A ∧ ∀ n, (s n ∩ b).Infinite := by
  choose u hu hi ho using fun n =>
    small_escape ha (hs n) (hb.trans_le boundingNumber_le_almostDisjointnessNumber)
  obtain ⟨b,hb',h,h'⟩ := diagonal_orthogonal hb u ho
  refine ⟨b,hb'.trans (iUnion_mono hu),h,fun n hf => hi n ?_⟩
  apply ((h' n).union hf).subset
  intro x hx
  by_cases hxb : x ∈ b
  · exact Or.inr ⟨hu n hx,hxb⟩
  · exact Or.inl ⟨hx,hxb⟩

theorem completely_separable_extension (h : almostDisjointnessNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ CompletelySeparable D := by
  let P (s : Set ℕ) (D : Set (Set ℕ)) := ¬ InIdeal D s → ∃ a ∈ D, a ⊆ s
  have step (s : Set ℕ) (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B) (hs : #B < 𝔠) :
      ∃ b, ADFamily (insert b B) ∧ ∀ D, insert b B ⊆ D → P s D := by
    by_cases hj : InIdeal B s
    · obtain ⟨b,hb'⟩ := hb.1.nonempty
      exact ⟨b,by rw [insert_eq_of_mem hb']; exact hb.2,fun _ he h' =>
        (h' (ideal_grow ((subset_insert _ _).trans he) hj)).elim⟩
    obtain ⟨b,hbs,hi,ho⟩ := small_escape hb.2 hj (hs.trans_eq h.symm)
    exact ⟨b,ad_insert_orthogonal hb.2 hi ho,fun _ he _ => ⟨b,he (mem_insert _ _),hbs⟩⟩
  obtain ⟨D,he,hd,hp⟩ := run_ad (by simp only [mk_set,mk_nat,two_power_aleph0,le_refl]) P ha hc step
  exact ⟨D,he,hd,hp⟩

theorem tight_separable_extension (h : boundingNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ CompletelySeparable D ∧ Tight D ∧
      ∀ s : ℕ → Set ℕ, (∀ n, ¬ InIdeal D (s n)) →
        ∃ b ∈ D, b ⊆ (⋃ n, s n) ∧ ∀ n, (s n ∩ b).Infinite := by
  let P (s : ℕ → Set ℕ) (D : Set (Set ℕ)) := (∀ n, ¬ InIdeal D (s n)) →
    ∃ b ∈ D, b ⊆ (⋃ n, s n) ∧ ∀ n, (s n ∩ b).Infinite
  have step (s : ℕ → Set ℕ) (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B) (hs : #B < 𝔠) :
      ∃ b, ADFamily (insert b B) ∧ ∀ D, insert b B ⊆ D → P s D := by
    by_cases hj : ∀ n, ¬ InIdeal B (s n)
    · obtain ⟨b,hbs,ho,hi⟩ := simultaneous_escape hb.2 (hs.trans_eq h.symm) s hj
      exact ⟨b,ad_insert_orthogonal hb.2 ((hi 0).mono inter_subset_right) ho,
        fun _ he _ => ⟨b,he (mem_insert _ _),hbs,hi⟩⟩
    obtain ⟨b,hb'⟩ := hb.1.nonempty
    exact ⟨b,by rw [insert_eq_of_mem hb']; exact hb.2,fun _ he h' =>
      (hj (fun n hn => h' n (ideal_grow ((subset_insert _ _).trans he) hn))).elim⟩
  have ht : #(ℕ → Set ℕ) ≤ 𝔠 := by
    simp only [mk_arrow,lift_id,mk_set,mk_nat,two_power_aleph0,continuum_power_aleph0,le_refl]
  obtain ⟨D,he,hd,hp⟩ := run_ad ht P ha hc step
  refine ⟨D,he,⟨hd,fun s hs => ?_⟩,⟨hd,fun s hs => ?_⟩,hp⟩
  · obtain ⟨b,hb,hbs,_⟩ := hp (fun _ => s) (fun _ => hs)
    exact ⟨b,hb,hbs.trans (iUnion_subset (fun _ => Subset.rfl))⟩
  · obtain ⟨b,hb,_,hi⟩ := hp s hs
    exact ⟨b,inIdeal_of_mem hb,hi⟩

theorem completely_separable_of_a_eq_c (h : almostDisjointnessNumber = 𝔠) :
    ∃ D, CompletelySeparable D ∧ MAD D ∧ #D = 𝔠 := by
  obtain ⟨A,ha,hc⟩ := countable_seed
  obtain ⟨D,_,hd⟩ := completely_separable_extension h ha
    ((le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum)
  exact ⟨D,hd,hd.mad,le_antisymm (by simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le D)
    (h.ge.trans (almostDisjointnessNumber_le hd.mad))⟩

theorem tight_of_b_eq_c (h : boundingNumber = 𝔠) :
    ∃ D, Tight D ∧ CompletelySeparable D ∧ MAD D ∧ #D = 𝔠 := by
  obtain ⟨A,ha,hc⟩ := countable_seed
  obtain ⟨D,_,hd,ht,_⟩ := tight_separable_extension h ha
    ((le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum)
  exact ⟨D,ht,hd,hd.mad,le_antisymm (by simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le D)
    (h.ge.trans (boundingNumber_le_mad_card hd.mad))⟩

end InfinitaryCombinatorics.MADTheory
