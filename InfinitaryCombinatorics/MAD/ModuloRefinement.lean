import InfinitaryCombinatorics.MAD.ModuloDiagonal
import InfinitaryCombinatorics.MAD.ModuloSupport

/-! Refining a positive set for the generated ideal to an orthogonal
positive subset. For countable families, P⁺ alone suffices. -/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)} {X : Set ℕ}

/-- Include the complement of X among the tests so that restricting
the resulting diagonal to X preserves positivity. -/
private theorem refine_of_small_tail_inter (hj : Admissible J)
    (hplus : PositivePseudointersections J) (T : ℕ → Set ℕ) (dec : Antitone T)
    (pos : ∀ n, Positive J (T n)) (sub : T 0 ⊆ X)
    (thin : ∀ b ∈ A, ∃ n, J.Small (· ∈ (T n ∩ b : Set ℕ))) :
    ∃ Y ⊆ X, Positive J Y ∧ ∀ a ∈ A, J.Small (· ∈ (Y ∩ a : Set ℕ)) := by
  have thin' : ∀ b ∈ insert Xᶜ A, ∃ n, J.Small (· ∈ (T n ∩ b : Set ℕ)) := by
    intro b hb
    rcases mem_insert_iff.mp hb with rfl|h
    · exact ⟨0,J.subset_small J.empty_small fun _ hx => hx.2 (sub hx.1)⟩
    exact thin _ h
  obtain ⟨Z,hZ,ho⟩ := positive_orthogonal_of_small_tail_inter hj hplus T dec pos thin'
  refine ⟨Z ∩ X,inter_subset_right,?_,fun a ha => ?_⟩
  · intro hs
    apply hZ
    apply J.subset_small (J.union_small hs (ho Xᶜ (mem_insert _ _)))
    exact fun x hx => (em (x ∈ X)).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
  · exact J.subset_small (ho _ (Or.inr ha)) fun _ hx => ⟨hx.1.1,hx.2⟩

/-- With only finitely many positive traces one may simply delete all
of them from the target set. -/
private theorem refine_of_finite_support (hx : Positive (generatedMod J A) X)
    (hf : (supportMod J A X).Finite) :
    ∃ Y ⊆ X, Positive J Y ∧ ∀ a ∈ A, J.Small (· ∈ (Y ∩ a : Set ℕ)) := by
  refine ⟨X \ ⋃₀ supportMod J A X,sdiff_subset,?_,fun a ha => ?_⟩
  · exact fun hs => hx ((generatedMod_small J A X).mpr ⟨_,hf,fun _ h => h.1,hs⟩)
  · by_contra h
    have m : a ∈ supportMod J A X :=
      ⟨ha,fun hs => h (J.subset_small hs fun _ hy => ⟨hy.1.1,hy.2⟩)⟩
    exact h (J.subset_small J.empty_small fun _ hy => hy.1.2 ⟨a,m,hy.2⟩)

theorem ADMod.refine_positive (ha : ADMod J A) (hj : Admissible J) (hp : PIdeal J)
    (hplus : PositivePseudointersections J) (hc : #A < boundingNumber)
    {X : Set ℕ} (hx : Positive (generatedMod J A) X) :
    ∃ Y ⊆ X, Positive J Y ∧ ∀ a ∈ A, J.Small (· ∈ (Y ∩ a : Set ℕ)) := by
  rcases (supportMod J A X).finite_or_infinite with hf|hi
  · exact refine_of_finite_support hx hf
  let u : ℕ ↪ supportMod J A X := hi.natEmbedding _
  let e : ℕ ↪ A := ⟨fun n => ⟨(u n).val,(u n).property.1⟩,
    fun _ _ h => u.injective (Subtype.ext (congrArg (fun x : A => x.val) h))⟩
  obtain ⟨g,hg⟩ := ha.truncate_rows hp (bounding_of_card_lt hc) e
  let T (m : ℕ) := X ∩ ⋃ n ≥ m, (e n).val \ Iio (g n)
  have dec : Antitone T := by
    rintro i j hij x ⟨hx,he⟩
    obtain ⟨n,hn,hxn⟩ := mem_iUnion₂.mp he
    exact ⟨hx,mem_iUnion₂.mpr ⟨n,hij.trans hn,hxn⟩⟩
  have pos (n : ℕ) : Positive J (T n) := by
    intro hs
    apply (show Positive J (X ∩ (e n).val) from (u n).property.2)
    apply J.subset_small (J.union_small (hj.finite_small (finite_lt_nat (g n))) hs)
    rintro x ⟨hx,he⟩
    by_cases h : x < g n
    · exact Or.inl h
    exact Or.inr ⟨hx,mem_iUnion₂.mpr ⟨n,le_rfl,he,h⟩⟩
  refine refine_of_small_tail_inter hj hplus T dec pos inter_subset_left ?_
  intro b hb
  obtain ⟨m,hm⟩ := hg b hb
  exact ⟨m,J.subset_small hm fun _ he => ⟨he.1.2,he.2⟩⟩

/-- For a countable family, remove the first n members completely at
stage n. The target's positivity for the generated ideal suffices to
keep every stage positive. -/
theorem refine_fin_inter_of_countable (hj : Admissible J)
    (hplus : PositivePseudointersections J) (hc : A.Countable)
    {X : Set ℕ} (hx : Positive (generatedMod J A) X) :
    ∃ Y ⊆ X, Positive J Y ∧ ∀ a ∈ A, (Y ∩ a).Finite := by
  by_cases ne : A.Nonempty
  · obtain ⟨u,hu⟩ := hc.exists_eq_range ne
    let T (n : ℕ) := X \ ⋃₀ (u '' Iio n)
    have dec : Antitone T := by
      rintro m n h x ⟨hx,ho⟩
      refine ⟨hx,?_⟩
      rintro ⟨_,⟨i,hi,rfl⟩,hxi⟩
      have lt : i < n := Nat.lt_of_lt_of_le hi h
      exact ho ⟨_,⟨i,lt,rfl⟩,hxi⟩
    have pos (n : ℕ) : Positive J (T n) := by
      intro hs
      apply hx
      refine (generatedMod_small J A X).mpr ⟨u '' Iio n,(finite_Iio n).image u,?_,hs⟩
      rw [hu]
      exact image_subset_range _ _
    obtain ⟨Z,hZ,hsub⟩ := hplus T dec pos
    refine ⟨Z ∩ X,inter_subset_right,?_,?_⟩
    · intro hs
      apply hZ
      refine J.subset_small (J.union_small hs (hj.finite_small (hsub 0))) ?_
      intro x h
      by_cases hx' : x ∈ X
      · exact Or.inl ⟨h,hx'⟩
      · exact Or.inr ⟨h,fun m => hx' m.1⟩
    intro a ha
    obtain ⟨i,rfl⟩ := show a ∈ range u from hu ▸ ha
    exact (hsub (i+1)).subset fun _ he =>
      ⟨he.1.1,fun h => h.2 ⟨_,⟨i,Nat.lt_succ_self i,rfl⟩,he.2⟩⟩
  · exact ⟨X,Subset.rfl,fun h => hx (le_generatedMod J A _ h),fun a ha => (ne ⟨a,ha⟩).elim⟩

theorem refine_positive_of_countable (hj : Admissible J)
    (hplus : PositivePseudointersections J) (hc : A.Countable)
    {X : Set ℕ} (hx : Positive (generatedMod J A) X) :
    ∃ Y ⊆ X, Positive J Y ∧ ∀ a ∈ A, J.Small (· ∈ (Y ∩ a : Set ℕ)) := by
  obtain ⟨Y,sub,pos,thin⟩ := refine_fin_inter_of_countable hj hplus hc hx
  exact ⟨Y,sub,pos,fun a ha => hj.finite_small (thin a ha)⟩

theorem MaximalMod.uncountable_of_pPlus (hm : MaximalMod J A) (hi : A.Infinite)
    (hj : Admissible J) (hplus : PositivePseudointersections J) : ¬ A.Countable := by
  intro hc
  have pos : Positive (generatedMod J A) univ := hm.1.generatedMod_proper hi
  obtain ⟨Y,_,hY,ho⟩ := refine_positive_of_countable hj hplus hc pos
  obtain ⟨a,ha,hit⟩ := hm.2 Y hY
  exact hit (ho a ha)

theorem MaximalMod.uncountable_of_fsigma (hm : MaximalMod J A) (hi : A.Infinite)
    (hj : Admissible J) (hf : FSigma J) : ¬ A.Countable :=
  hm.uncountable_of_pPlus hi hj hf.positivePseudointersections

end InfinitaryCombinatorics.MADTheory
