import InfinitaryCombinatorics.MAD.SimultaneousFSigma

/-!
# Simultaneous complete separability under 𝔭 = 𝔠

There are at most continuum many Fσ ideals. Bookkeeping therefore
handles every pair of an ideal and a target using the same ordinary
almost disjoint family. A finite intersection with each old member
preserves compatibility with all the ideals at once.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants
variable {B : Set (Set ℕ)}

/-- Other persistent requirements may be interleaved with the ideal
and target pairs in the very same recursion. -/
theorem simultaneous_fsigma_with (pc : pseudoIntersectionNumber = 𝔠)
    (hb : R0.AlmostDisjoint B) (size : #B < 𝔠)
    {T : Type} (ht : #T ≤ 𝔠) (Q : T → Set (Set ℕ) → Prop)
    (pay : ∀ t A, R0.AlmostDisjoint A → #A < 𝔠 →
      ∃ b, ADFamily (insert b A) ∧ ∀ D, insert b A ⊆ D → Q t D) :
    ∃ A, B ⊆ A ∧ SimultaneousFSigma A ∧ ∀ t, Q t A := by
  let I := {J : SetIdeal ℕ | FSigma J}
  have card : #(I × Set ℕ) ≤ 𝔠 := by
    simp only [mk_prod,lift_id,mk_set,mk_nat,two_power_aleph0]
    exact (mul_le_mul' FSigma.card_le le_rfl).trans_eq (mul_eq_self aleph0_lt_continuum.le)
  let P (t : I × Set ℕ) (A : Set (Set ℕ)) :=
    Admissible t.1.val → Positive (generatedMod t.1.val A) t.2 →
      ∃ a ∈ A, Positive t.1.val a ∧ a ⊆ t.2
  have step (t : I × Set ℕ) (A : Set (Set ℕ)) (ha : R0.AlmostDisjoint A) (sm : #A < 𝔠) :
      ∃ b, ADFamily (insert b A) ∧ ∀ D, insert b A ⊆ D → P t D := by
    by_cases ok : Admissible t.1.val ∧ Positive (generatedMod t.1.val A) t.2
    · obtain ⟨b,sub,pos,thin⟩ :=
        refine_fin_inter_of_lt_p t.1.property (sm.trans_eq pc.symm) ok.2
      have inf : b.Infinite := fun fin => pos (ok.1.finite_small fin)
      exact ⟨b,ad_insert_orthogonal ha.2 inf thin,fun _ inc _ _ =>
        ⟨b,inc (mem_insert _ _),pos,sub⟩⟩
    obtain ⟨b,mem⟩ := ha.1.nonempty
    refine ⟨b,?_,?_⟩
    · rw [insert_eq_of_mem mem]
      exact ha.2
    intro D inc hj pos
    have le : PcfProject.Ideal.Le (generatedMod t.1.val A) (generatedMod t.1.val D) :=
      generatedMod_le_iff.mpr ⟨le_generatedMod _ _,fun _ h => generatedMod_mem _ (inc (Or.inr h))⟩
    exact (ok ⟨hj,fun hs => pos (le _ hs)⟩).elim
  let : Nonempty ((I × Set ℕ) ⊕ T) := ⟨Sum.inl (⟨dyadicWidth,dyadic_fsigma⟩,∅)⟩
  have num : #((I × Set ℕ) ⊕ T) ≤ 𝔠 := by
    simp only [mk_sum,lift_id]
    exact (add_le_add card ht).trans_eq (Cardinal.add_eq_self aleph0_le_continuum)
  obtain ⟨A,sub,ad,hit⟩ := run_ad num (Sum.elim P Q) hb size (by
    rintro (t | t)
    · exact step t
    · exact pay t)
  exact ⟨A,sub,⟨ad,fun J hj hf X => hit (.inl (⟨J,hf⟩,X)) hj⟩,fun t => hit (.inr t)⟩

theorem simultaneous_fsigma_extension (pc : pseudoIntersectionNumber = 𝔠)
    (hb : R0.AlmostDisjoint B) (size : #B < 𝔠) :
    ∃ A, B ⊆ A ∧ SimultaneousFSigma A := by
  obtain ⟨A,sub,h,_⟩ := simultaneous_fsigma_with pc hb size
    (show #Empty ≤ 𝔠 by simp) (fun _ _ => True) (fun t => nomatch t)
  exact ⟨A,sub,h⟩

/-- There is no restriction on the number of prescribed ideals when an
ordinary seed already has infinitely many positive members for each one.
Different ideals may use different subfamilies of the seed. -/
theorem simultaneous_fsigma_on_seed (pc : pseudoIntersectionNumber = 𝔠)
    (hb : R0.AlmostDisjoint B) (size : #B < 𝔠)
    {I : Type} (J : I → SetIdeal ℕ) (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i))
    (live : ∀ i, {b ∈ B | Positive (J i) b}.Infinite) :
    ∃ A, B ⊆ A ∧ SimultaneousFSigma A ∧
      ∀ i, CompletelySeparableMod (J i) {a ∈ A | Positive (J i) a} ∧
        #{a ∈ A | Positive (J i) a} = 𝔠 := by
  obtain ⟨A,sub,h⟩ := simultaneous_fsigma_extension pc hb size
  refine ⟨A,sub,h,fun i => ?_⟩
  have inf : {a ∈ A | Positive (J i) a}.Infinite := by
    apply (live i).mono
    exact fun _ m => ⟨sub m.1,m.2⟩
  have cs := h.complete (ad i) (fs i) inf
  exact ⟨cs,cs.card (ad i)⟩

end InfinitaryCombinatorics.MADTheory
