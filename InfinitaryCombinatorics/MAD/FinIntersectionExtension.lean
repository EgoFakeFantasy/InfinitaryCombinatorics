import InfinitaryCombinatorics.MAD.BlockExtension

/-!
# Extending a small AD seed to a fin-intersecting MAD

Corral–Rodrigues, arXiv:2212.01484v2, Theorem 14. The proof works with
the exact retained traces of the R0 snapshot. At stage i a request for j ≤ i
is evaluated on I_j, not on the current I_i. All previous finite tests are
handled simultaneously. A covered block union is discharged by Lemma 9.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants BlockExtension
variable {A : Set (Set ℕ)} {C : FinSequence ℕ} {I : Set ℕ}

/-- It suffices to intersect finite lists of members, counting precisely
those whose traces on I are infinite. This does not require injective traces. -/
theorem centered_of_rows
    (hr : ∀ F ⊆ A, F.Finite → (∀ a ∈ F, (I ∩ R0.trace C a).Infinite) →
      (rows C I F).Infinite) :
    R0.Centered (R0.retainedTraces C A I) := by
  classical
  intro G hG hg _
  choose g hga hge using fun t : G => (hG t.property).2
  letI := hg.fintype
  have hi := hr (range g) (range_subset_iff.mpr hga) (finite_range g) (by
    rintro _ ⟨t,rfl⟩
    rw [← hge t]
    exact (hG t.property).1)
  apply hi.mono
  rintro n ⟨hn,ht⟩
  apply mem_iInter₂.mpr
  intro t h
  have he : t = I ∩ R0.trace C (g ⟨t,h⟩) := hge ⟨t,h⟩
  rw [he]
  exact ⟨hn,ht _ (mem_range_self _)⟩

private theorem centered_stage {m : Selector} {q : CIndex → Task}
    {f : CIndex → Set ℕ} {j : CIndex} (paid : ∀ i, Paid m A q f i)
    (hj : q j = (C,∅)) (he : I = m C (before A f j)) (hi : I.Infinite)
    (thin : ∀ a ∈ before A f j, ¬ R0.Splits (R0.trace C a) I)
    (live : ∀ J : Set ℕ, J.Infinite → ¬ InIdeal (A ∪ range f) (blockUnion C J)) :
    R0.Centered (R0.retainedTraces C (A ∪ range f) I) := by
  classical
  apply centered_of_rows
  intro F
  refine (measure (Set.ncard : Set (Set ℕ) → ℕ)).wf.induction
    (C := fun E => E ⊆ A ∪ range f → E.Finite →
      (∀ a ∈ E, (I ∩ R0.trace C a).Infinite) → (rows C I E).Infinite) F ?_
  intro F ih sub hf hits
  by_cases old : F ⊆ before A f j
  · have bad := hf.biUnion (t := fun a => I \ R0.trace C a) fun a h =>
      not_infinite.mp (fun hin => thin _ (old h) ⟨hits a h,hin⟩)
    apply (hi.diff bad).mono
    rintro n ⟨hn,h⟩
    exact ⟨hn,fun a ha => by_contradiction fun hn' =>
      h (mem_iUnion₂.mpr ⟨a,ha,hn,hn'⟩)⟩
  obtain ⟨i,hf',earlier⟩ := last_member (BlockExtension.injective paid) hf sub
    (fun h => old (h.trans subset_union_left))
  have le : j ≤ i := by
    by_contra! lt
    apply old
    intro a ha
    by_cases h : a = f i
    · exact Or.inr ⟨i,lt,h.symm⟩
    rcases earlier ⟨ha,h⟩ with h' | ⟨k,hk,rfl⟩
    · exact Or.inl h'
    · exact Or.inr ⟨k,lt_trans hk lt,rfl⟩
  let G := F \ {f i}
  have hG := hf.diff (t := {f i})
  have small : G.ncard < F.ncard := ncard_lt_ncard (diff_singleton_ssubset.mpr hf') hf
  have inf := ih G small (diff_subset.trans sub) hG (fun a h => hits a h.1)
  have step := (paid i).meets j le G earlier hG
  rw [hj] at step
  simp only [request,← he,diff_empty] at step
  have h' := infinite_trace_iff.mpr (step (fun h =>
    live _ inf (ideal_grow (before_subset _ _ _) h)))
  apply h'.mono
  rintro n ⟨⟨hn,ht⟩,hit⟩
  refine ⟨hn,fun a ha => ?_⟩
  by_cases e : a = f i
  · exact e.symm ▸ hit
  · exact ht a ⟨ha,e⟩

/-- Theorem 14. No regularity of the continuum is assumed. The output
extends the prescribed infinite AD family and has size exactly c. -/
theorem finIntersecting_extension (hap : almostDisjointSeparationNumber = 𝔠)
    (hs : R0.splittingNumber = 𝔠) (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ R0.FinIntersecting D := by
  classical
  have choose_mark (C : FinSequence ℕ) (B : Set (Set ℕ)) :
      ∃ I : Set ℕ, #B < 𝔠 → I.Infinite ∧ ∀ a ∈ B, ¬ R0.Splits (R0.trace C a) I := by
    by_cases h : #B < 𝔠
    · obtain ⟨I,_,hi,ht⟩ := thin_tests infinite_univ
        ((mk_image_le (s := B) (f := R0.trace C)).trans_lt (h.trans_eq hs.symm))
      exact ⟨I,fun _ => ⟨hi,fun _ ham => ht _ (mem_image_of_mem _ ham)⟩⟩
    · exact ⟨∅,fun h' => (h h').elim⟩
  choose m hm using choose_mark
  obtain ⟨q,hq⟩ := schedule
  obtain ⟨f,paid⟩ := recursion hap ha hc m q
  obtain ⟨hD,hd⟩ := BlockExtension.maximal ha hq paid
  refine ⟨_,subset_union_left,hD,hd,fun C => ?_⟩
  by_cases alive : ∀ J : Set ℕ, J.Infinite → ¬ InIdeal (A ∪ range f) (blockUnion C J)
  · obtain ⟨j,hj⟩ := hq (C,∅)
    obtain ⟨hi,ht⟩ := hm C _ (before_card hc f j)
    exact ⟨_,hi,centered_stage paid hj rfl hi ht alive⟩
  · push Not at alive
    obtain ⟨J,hJ,h⟩ := alive
    obtain ⟨I,_,hi,h'⟩ := thin_covered_blocks hD.1.2 hJ h
    exact ⟨I,hi,h'⟩

/-- Topological consumer on the same extension, not on a replacement MAD. -/
theorem finIntersecting_hyperspace_extension (hap : almostDisjointSeparationNumber = 𝔠)
    (hs : R0.splittingNumber = 𝔠) (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ R0.FinIntersecting D ∧
      Pseudocompact (Exp (TBE.PsiSpace D)) := by
  obtain ⟨D,h,hm,he,hf⟩ := finIntersecting_extension hap hs ha hc
  exact ⟨D,h,hm,he,hf,TBE.PsiSpace.hyperspace_of_finIntersecting hm hf⟩

/-- In particular p = c gives the same generic construction. -/
theorem finIntersecting_extension_of_p_eq_c (hp : pseudoIntersectionNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ R0.FinIntersecting D ∧
      Pseudocompact (Exp (TBE.PsiSpace D)) := by
  have hap : almostDisjointSeparationNumber = 𝔠 := le_antisymm
    (separation_bounds.2.trans (boundingNumber_le_almostDisjointnessNumber.trans
      (spectrum_bounds spectrum_min.1).2)) (hp.symm.le.trans separation_bounds.1)
  have hs : R0.splittingNumber = 𝔠 := by
    obtain ⟨S,_,he⟩ := R0.exists_minimal_splitting
    refine le_antisymm ?_ (hp.symm.le.trans pseudo_bounds.2)
    rw [← he]
    simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le S
  exact finIntersecting_hyperspace_extension hap hs ha hc

end InfinitaryCombinatorics.MADTheory
