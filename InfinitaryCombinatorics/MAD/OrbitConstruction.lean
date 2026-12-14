import InfinitaryCombinatorics.MAD.OrbitLimit

/-!
# Tight, completely separable MAD families with orbit reductions

The continuum recursion for Guzmán, *Katětov order on MAD families*,
§5, Theorem 55. Each stage supplies a new injection and a seed (possibly
a repeated seed when a row is already small). Generator pullbacks are
checked in the final family, including all members obtained later.
-/

namespace InfinitaryCombinatorics.MADTheory.Orbit
open Set Cardinal Invariants

noncomputable section

variable {A : Set (Set ℕ)} {S : Set Shift}

/-- The obligations from one pair of choices survive every later
extension, whether or not the earlier positive sets remain positive. -/
def Meets (X : ℕ → Set ℕ) (T : Set Shift) (B : Set (Set ℕ)) : Prop :=
  (¬ InIdeal (family T B) (X 0) → ∃ f ∈ T, range f ⊆ X 0) ∧
  ((∀ n, ¬ InIdeal (family T B) (X n)) →
    ∃ b ∈ B, b ⊆ (⋃ n, X n) ∧ ∀ n, (X n ∩ b).Infinite)

def Advances (S : Set Shift) (A : Set (Set ℕ)) (X : ℕ → Set ℕ)
    (z : Shift × Set ℕ) : Prop :=
  Good (insert z.1 S) (insert z.2 A) ∧
  ∀ T B, insert z.1 S ⊆ T → insert z.2 A ⊆ B → Meets X T B

theorem Good.advance (hg : Good S A) (hai : A.Infinite)
    (hs : #S < boundingNumber) (ha : #A < boundingNumber) (X : ℕ → Set ℕ) :
    ∃ z, Advances S A X z := by
  classical
  have inject : ∃ f : Shift, Good (insert f S) A ∧
      (¬ InIdeal (family S A) (X 0) → range f ⊆ X 0) := by
    by_cases hx : ¬ InIdeal (family S A) (X 0)
    · obtain ⟨f,hf,h⟩ := hg.positive_shift hs ha hx
      exact ⟨f,h,fun _ => hf⟩
    have hi : R0.AlmostDisjoint (family S A) :=
      ⟨hai.mono (subset_family S hg.ad),hg.family_ad⟩
    obtain ⟨f,_,h⟩ := hg.positive_shift hs ha (ideal_proper_of_infinite_ad hi)
    exact ⟨f,h,fun h' => (hx h').elim⟩
  obtain ⟨f,hg',hf⟩ := inject
  have hf' : #(insert f S : Set Shift) < boundingNumber := by
    rw [← singleton_union]
    refine (mk_union_le _ _).trans_lt
      (add_lt_of_lt aleph0_lt_boundingNumber.le ?_ hs)
    simp only [mk_singleton]
    exact one_lt_aleph0.trans aleph0_lt_boundingNumber
  have seed : ∃ b, Good (insert f S) (insert b A) ∧
      ((∀ n, ¬ InIdeal (family (insert f S) A) (X n)) →
        b ⊆ (⋃ n, X n) ∧ ∀ n, (X n ∩ b).Infinite) := by
    by_cases hx : ∀ n, ¬ InIdeal (family (insert f S) A) (X n)
    · obtain ⟨b,hb,hi,h⟩ := hg'.positive_seed hf' ha X hx
      exact ⟨b,h,fun _ => ⟨hb,hi⟩⟩
    obtain ⟨b,hb⟩ := hai.nonempty
    exact ⟨b,by rw [insert_eq_of_mem hb]; exact hg',fun h' => (hx h').elim⟩
  obtain ⟨b,h,hb⟩ := seed
  refine ⟨(f,b),h,fun T B hT hB => ?_⟩
  have hs' : S ⊆ T := (subset_insert f S).trans hT
  have ha' : A ⊆ B := (subset_insert b A).trans hB
  exact ⟨fun hx => ⟨f,hT (mem_insert _ _),hf (fun k =>
    hx (ideal_grow (family_mono hs' ha') k))⟩,
    fun hx => ⟨b,hB (mem_insert _ _),hb (fun n k =>
      hx n (ideal_grow (family_mono hT ha') k))⟩⟩

private theorem range_stage {X : Type} (f : CIndex → X) (i : CIndex) :
    range (fun j : Iio i => f j.1) = f '' Iio i := by
  ext x
  exact ⟨fun ⟨j,h⟩ => ⟨_,j.property,h⟩,fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩

/-- Simultaneous recursion over the initial ordinal of the continuum.
Every final requirement is certified by one earlier pair of choices. -/
theorem construction (h : boundingNumber = 𝔠) (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ S B, A ⊆ B ∧ Good S B ∧ ∀ X, Meets X S B := by
  classical
  have card : #(ℕ → Set ℕ) ≤ 𝔠 := by
    simp only [mk_arrow,lift_id,mk_set,mk_nat,two_power_aleph0,continuum_power_aleph0,le_refl]
  obtain ⟨q,hq⟩ := continuum_schedule _ card
  have pick (i : CIndex) (S : Set Shift) (B : Set (Set ℕ)) :
      ∃ z, Good S B → B.Infinite → #S < 𝔠 → #B < 𝔠 → Advances S B (q i) z := by
    by_cases H : Good S B ∧ B.Infinite ∧ #S < 𝔠 ∧ #B < 𝔠
    · obtain ⟨z,hz⟩ := H.1.advance H.2.1 (H.2.2.1.trans_eq h.symm)
        (H.2.2.2.trans_eq h.symm) (q i)
      exact ⟨z,fun _ _ _ _ => hz⟩
    · exact ⟨(Function.Embedding.refl _,∅),fun a b c d => (H ⟨a,b,c,d⟩).elim⟩
  let z : CIndex → Shift × Set ℕ := wellFounded_lt.fix fun i v =>
    (pick i (range (fun j : Iio i => (v j.val j.property).1))
      (A ∪ range (fun j : Iio i => (v j.val j.property).2))).choose
  let f (i : CIndex) := (z i).1
  let b (i : CIndex) := (z i).2
  let F (i : CIndex) := f '' Iio i
  let B (i : CIndex) := A ∪ b '' Iio i
  have ok (i : CIndex) : Advances (F i) (B i) (q i) (z i) := by
    refine wellFounded_lt.induction (C := fun j => Advances (F j) (B j) (q j) (z j)) i ?_
    intro j ih
    have e : z j = (pick j (F j) (B j)).choose := by
      have eq : z j = (pick j (range (fun k : Iio j => f k.1))
          (A ∪ range (fun k : Iio j => b k.1))).choose := WellFounded.fix_eq _ _ _
      rw [range_stage,range_stage] at eq
      exact eq
    have hg := Good.past ha.2 f b (Iio j) (fun k hk => (ih k hk).1)
    have hj : #(Iio j) < 𝔠 := lt_ord.mp (Ordinal.typein_lt_self j)
    have hi : #(B j) < 𝔠 := (mk_union_le _ _).trans_lt
      (add_lt_of_lt aleph0_lt_continuum.le hc (mk_image_le.trans_lt hj))
    rw [e]
    exact (pick j (F j) (B j)).choose_spec hg (ha.1.mono subset_union_left)
      (mk_image_le.trans_lt hj) hi
  refine ⟨f '' univ,A ∪ b '' univ,subset_union_left,
    Good.past ha.2 f b univ (fun i _ => (ok i).1),?_⟩
  intro X
  obtain ⟨i,rfl⟩ := hq X
  exact (ok i).2 _ _ (insert_subset (mem_image_of_mem f (mem_univ i))
    (image_mono (subset_univ _))) (insert_subset (Or.inr (mem_image_of_mem b (mem_univ i)))
      (union_subset_union_right _ (image_mono (subset_univ _))))

/-- One and the same maximal family has the seed extension, prescribed
row hits, exact size, and an injection into each final positive set
pulling each final generator back to a small set. -/
theorem tight_orbit_extension (h : boundingNumber = 𝔠) (ha : R0.AlmostDisjoint A)
    (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ CompletelySeparable D ∧ Tight D ∧
      (∀ s, ¬ InIdeal D s → ∃ f : ℕ → ℕ, range f ⊆ s ∧ Function.Injective f ∧
        ∀ a ∈ D, InIdeal D (f ⁻¹' a)) ∧
      ∀ X : ℕ → Set ℕ, (∀ n, ¬ InIdeal D (X n)) →
        ∃ b ∈ D, b ⊆ (⋃ n, X n) ∧ ∀ n, (X n ∩ b).Infinite := by
  obtain ⟨S,B,hab,hg,hmeet⟩ := construction h ha hc
  have cov : Covers S B := fun s => (hmeet (fun _ => s)).1
  have cs := cov.separable ⟨ha.1.mono hab,hg.ad⟩ hg.family_ad
  have hsub := subset_family S hg.ad
  have rows (X : ℕ → Set ℕ) (hx : ∀ n, ¬ InIdeal (family S B) (X n)) :
      ∃ b ∈ family S B, b ⊆ (⋃ n, X n) ∧ ∀ n, (X n ∩ b).Infinite := by
    obtain ⟨b,hb,hs,hi⟩ := (hmeet X).2 hx
    exact ⟨b,hsub hb,hs,hi⟩
  refine ⟨family S B,hab.trans hsub,cs.mad,?_,cs,⟨cs.1,?_⟩,fun _ => cov.maps,rows⟩
  · apply le_antisymm
    · simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le (family S B)
    · exact h.ge.trans
        (boundingNumber_le_almostDisjointnessNumber.trans (almostDisjointnessNumber_le cs.mad))
  · intro X hx
    obtain ⟨b,hb,_,hi⟩ := rows X hx
    exact ⟨b,inIdeal_of_mem hb,hi⟩

end
end InfinitaryCombinatorics.MADTheory.Orbit
