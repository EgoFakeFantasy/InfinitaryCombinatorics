import InfinitaryCombinatorics.MAD.StrongTightBounds

/-!
# Strongly tight extensions of prescribed AD families

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Proposition 47.
Use the bounding-number form of the row lemma and retain a witness
inside the union of the rows. Constant positive tests then give
complete separability as well.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants
variable {A B : Set (Set ℕ)} {X : ℕ → Set ℕ}

/-- A test for a larger family was already a test for every subfamily. -/
theorem strong_test_mono (sub : A ⊆ B) (hx : StrongTest (generatedIdeal B) X) :
    StrongTest (generatedIdeal A) X :=
  ⟨hx.1,fun _ ha => hx.2 _ (ideal_grow sub ha)⟩

/-- Strong tests can be hit by actual members of the extension,
with no points outside their union. -/
def StrongMembers (A : Set (Set ℕ)) : Prop :=
  ∀ X, StrongTest (generatedIdeal A) X →
    ∃ b ∈ A, b ⊆ (⋃ n, X n) ∧ ∀ n, (X n ∩ b).Nonempty

theorem StrongMembers.strong (h : StrongMembers A) : StronglyTight (generatedIdeal A) := by
  intro X hx
  obtain ⟨b,hb,_,hit⟩ := h _ hx
  exact ⟨b,inIdeal_of_mem hb,hit⟩

theorem StrongMembers.separable (h : StrongMembers A) (ha : R0.AlmostDisjoint A) :
    CompletelySeparable A := by
  refine ⟨ha,fun s hs => ?_⟩
  obtain ⟨b,hb,sub,_⟩ := h (fun _ => s)
    (StrongTest.of_positive (generated_admissible ha) (fun _ => hs))
  exact ⟨b,hb,sub.trans (iUnion_subset fun _ => subset_rfl)⟩

theorem strong_step (h : boundingNumber = 𝔠) (X : ℕ → Set ℕ)
    (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B) (hc : #B < 𝔠) :
    ∃ b, ADFamily (insert b B) ∧ ∀ D, insert b B ⊆ D →
      StrongTest (generatedIdeal D) X →
      ∃ a ∈ D, a ⊆ (⋃ n, X n) ∧ ∀ n, (X n ∩ a).Nonempty := by
  by_cases old : StrongTest (generatedIdeal B) X
  · obtain ⟨b,sub,inf,ho,hit⟩ := strong_escape hb.2 (hc.trans_eq h.symm) old
    exact ⟨b,ad_insert_orthogonal hb.2 inf ho,
      fun _ ext _ => ⟨b,ext (mem_insert _ _),sub,hit⟩⟩
  obtain ⟨b,mem⟩ := hb.1.nonempty
  exact ⟨b,by rw [insert_eq_of_mem mem];exact hb.2,
    fun _ ext test => (old (strong_test_mono ((subset_insert _ _).trans ext) test)).elim⟩

theorem strong_extension (h : boundingNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ CompletelySeparable D ∧
      StronglyTight (generatedIdeal D) ∧ StrongMembers D := by
  have ht : #(ℕ → Set ℕ) ≤ 𝔠 := by
    simp only [mk_arrow,lift_id,mk_set,mk_nat,two_power_aleph0,continuum_power_aleph0,le_refl]
  obtain ⟨D,sub,hd,hit⟩ := run_ad ht (fun X D => StrongTest (generatedIdeal D) X →
    ∃ b ∈ D, b ⊆ (⋃ n, X n) ∧ ∀ n, (X n ∩ b).Nonempty) ha hc (strong_step h)
  have strong : StrongMembers D := hit
  have sep := strong.separable hd
  refine ⟨D,sub,sep.mad,le_antisymm ?_ ?_,sep,strong.strong,strong⟩
  · simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le D
  exact h.ge.trans (bounding_le_dominating.trans (dominating_le_strong hd strong.strong))

/-- In particular Proposition 47 in the stated hypothesis. The
seed uses the library's infinite-family convention. -/
theorem strong_extension_p (h : pseudoIntersectionNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ StronglyTight (generatedIdeal D) := by
  have low := tower_bounds.1.trans (tower_bounds.2.trans distributivity_le_bounding)
  have bc := le_antisymm (bounding_le_dominating.trans dominating_le_continuum) (h.ge.trans low)
  obtain ⟨D,sub,mad,_,_,ht,_⟩ := strong_extension bc ha hc
  exact ⟨D,sub,mad,ht⟩

end InfinitaryCombinatorics.MADTheory
