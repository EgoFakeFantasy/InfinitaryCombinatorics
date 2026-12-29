import InfinitaryCombinatorics.MAD.CommonRequirements

/-!
# One ordinary AD family positive for every prescribed ideal

The construction keeps all members positive for each of a fixed list
of ideals. Later requests can use any further admissible Fσ ideals.
The same member must meet all the requested sets within a common X.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants FSigmaRequest

variable {I : Type} {J : I → SetIdeal ℕ} {B : Set (Set ℕ)}

/-- Full positivity is required on the designated list, while positive
intersections can be requested for unrelated ideals. -/
structure CommonPositiveFamily (J : I → SetIdeal ℕ) (A : Set (Set ℕ)) : Prop where
  ordinary : R0.AlmostDisjoint A
  modulo : ∀ i, ADMod (J i) A
  answer : ∀ (X : Set ℕ) (E : Set FSigmaRequest), #E < pseudoIntersectionNumber → Ready J A X E →
    ∃ a ∈ A, Solves X E a

theorem common_positive_extension_with [Nonempty I] (pc : pseudoIntersectionNumber = 𝔠)
    (size : #I < 𝔠) (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i))
    (hb : R0.AlmostDisjoint B) (sb : #B < 𝔠) (live : ∀ i, ADMod (J i) B)
    {U : Type} (su : #U ≤ 𝔠) (Q : U → Set (Set ℕ) → Prop)
    (pay : ∀ t A, R0.AlmostDisjoint A → (∀ i, ADMod (J i) A) → #A < 𝔠 →
      ∃ b, ADFamily (insert b A) ∧ (∀ i, Positive (J i) b) ∧ ∀ D, insert b A ⊆ D → Q t D) :
    ∃ A, B ⊆ A ∧ CommonPositiveFamily J A ∧ ∀ t, Q t A := by
  let Requests := {E : Set FSigmaRequest | #E < pseudoIntersectionNumber}
  let T := Set ℕ × Requests
  have card : #T ≤ 𝔠 := by
    simp only [T,mk_prod,lift_id,mk_set,mk_nat,two_power_aleph0]
    exact (mul_le_mul' le_rfl (small_subfamilies_le_continuum FSigmaRequest.card_le)).trans_eq
      (mul_eq_self aleph0_le_continuum)
  let P (t : T) (A : Set (Set ℕ)) :=
    Ready J A t.1 t.2.val → ∃ a ∈ A, Solves t.1 t.2.val a
  let R (a : Set ℕ) (_ : Set ℕ) := ∀ i, Positive (J i) a
  have good (A : Set (Set ℕ)) (inf : A.Infinite) (pair : A.Pairwise R)
      (a) (m : a ∈ A) : ∀ i, Positive (J i) a := by
    obtain ⟨b,mem,ne⟩ := inf.exists_notMem_finite (finite_singleton a)
    exact pair m mem (fun eq => ne eq.symm)
  have step (t : T) (A) (ha : R0.AlmostDisjoint A) (pair : A.Pairwise R) (sm : #A < 𝔠) :
      ∃ b, (ADFamily (insert b A) ∧ (insert b A).Pairwise R) ∧
        ∀ D, insert b A ⊆ D → P t D := by
    by_cases ok : Ready J A t.1 t.2.val
    · obtain ⟨b,sub,thin,pos⟩ := ok.thin ha.2 (Subset.refl A) (sm.trans_eq pc.symm)
        (size.trans_eq pc.symm) ad fs t.2.property
      have pb (i) : Positive (J i) b := fun h => pos.1 i (le_generatedMod _ _ _ h)
      obtain ⟨i⟩ := ‹Nonempty I›
      have inf : b.Infinite := fun fin => pb i ((ad i).finite_small fin)
      refine ⟨b,⟨ad_insert_orthogonal ha.2 inf thin,?_⟩,fun _ inc _ =>
        ⟨b,inc (mem_insert _ _),sub,fun r hr h => pos.2 r hr (le_generatedMod _ _ _ h)⟩⟩
      intro c m _ _ _
      rcases mem_insert_iff.mp m with rfl | m
      · exact pb
      exact good A ha.1 pair _ m
    obtain ⟨b,m⟩ := ha.1.nonempty
    refine ⟨b,?_,fun _ inc ready => (ok (ready.of_subset (subset_insert _ _ |>.trans inc))).elim⟩
    rw [insert_eq_of_mem m]
    exact ⟨ha.2,pair⟩
  let : Nonempty T := ⟨∅,∅,by
    simpa [Requests] using aleph0_pos.trans (aleph0_lt_aleph_one.trans_le pseudo_bounds.1)⟩
  have init : B.Pairwise R := fun a m _ _ _ i => (live i).1 a m
  have mods (A) (ha : R0.AlmostDisjoint A) (pair : A.Pairwise R) (i) : ADMod (J i) A :=
    ⟨fun a m => good A ha.1 pair a m i,
      fun a m b n ne => (ad i).finite_small (ha.2.2 a m b n ne)⟩
  have count : #(T ⊕ U) ≤ 𝔠 := by
    simp only [mk_sum,lift_id]
    exact (add_le_add card su).trans_eq (Cardinal.add_eq_self aleph0_le_continuum)
  obtain ⟨A,inc,ha,pair,hit⟩ := run_ad_pair count (Sum.elim P Q) hb sb R init (by
    rintro (t|u) A ha pair small
    · exact step t A ha pair small
    obtain ⟨b,ab,pb,paid⟩ := pay u A ha (mods _ ha pair) small
    refine ⟨b,⟨ab,?_⟩,paid⟩
    intro c m _ _ _
    rcases mem_insert_iff.mp m with rfl | m
    · exact pb
    exact good A ha.1 pair _ m)
  exact ⟨A,inc,⟨ha,mods A ha pair,fun X E sm => hit (.inl (X,⟨E,sm⟩))⟩,
    fun u => hit (.inr u)⟩

theorem common_positive_extension [Nonempty I] (pc : pseudoIntersectionNumber = 𝔠)
    (size : #I < 𝔠) (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i))
    (hb : R0.AlmostDisjoint B) (sb : #B < 𝔠) (live : ∀ i, ADMod (J i) B) :
    ∃ A, B ⊆ A ∧ CommonPositiveFamily J A := by
  obtain ⟨A,sub,h,_⟩ := common_positive_extension_with pc size ad fs hb sb live
    (show #Empty ≤ 𝔠 by simp) (fun _ _ => True) (fun t => nomatch t)
  exact ⟨A,sub,h⟩

end InfinitaryCombinatorics.MADTheory
