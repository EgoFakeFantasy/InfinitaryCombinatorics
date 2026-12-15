import InfinitaryCombinatorics.MAD.GreedyTrace

/-!
# Pseudocompact MADs from ap = c

Corral–Rodrigues, *New examples of MAD families with pseudocompact
hyperspaces*, arXiv:2309.03405, Theorem 5. No splitting-number hypothesis.
The recursion pays **every** positive finite request, so one scheduling
of (C,P) is enough. Greedy choices can then be made after the recursion.
Only the new members need priorities. The seed is read off the final
ultrafilter, not required to meet all chosen traces in advance.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set Filter Topology MADTheory MADTheory.BlockExtension

variable {A : Set (Set ℕ)} {p : Ultrafilter ℕ} {C : FinSequence ℕ}
  {P J : Set ℕ}

/-- If P almost contains every member accepted by p, an ideal-small
remainder over a p-large set of indices forces the upper test at p. -/
theorem upper_of_small_remainder (hp : (p : Filter ℕ) ≤ atTop)
    (passes : ∀ a ∈ A, R0.trace C a ∈ p → (a \ P).Finite)
    (large : J ∈ p) (small : InIdeal A (blockUnion C J \ P)) :
    inside C P ∈ p := by
  obtain ⟨F,hf,hsub,hrest⟩ := small
  have avoid (a) (ha : a ∈ F) : ∀ᶠ n in (p : Filter ℕ),
      Disjoint (C.block n) (a \ P) := by
    by_cases hit : R0.trace C a ∈ p
    · exact (blocks_avoid C (passes a (hsub ha) hit)).filter_mono hp
    have miss : ∀ᶠ n in (p : Filter ℕ), n ∉ R0.trace C a :=
      Ultrafilter.compl_mem_iff_notMem.2 hit
    filter_upwards [miss] with n hn
    exact disjoint_left.mpr fun x hx ha' => hn ⟨x,ha'.1,hx⟩
  change ∀ᶠ n in (p : Filter ℕ), C.block n ⊆ P
  filter_upwards [show J ∈ (p : Filter ℕ) from large,hf.eventually_all.2 avoid,
    (blocks_avoid C hrest).filter_mono hp] with n hn hF hR
  intro x hx
  by_contra he
  have hxJ : x ∈ blockUnion C J := mem_iUnion₂.mpr ⟨n,hn,hx⟩
  apply disjoint_left.mp hR hx
  refine ⟨⟨hxJ,he⟩,fun h => ?_⟩
  obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp h
  exact disjoint_left.mp (hF a ha) hx ⟨hxa,he⟩

/-- Accept all points with p-large trace. If every almost cover satisfies
the corresponding upper test, this really is a nonempty limit. -/
theorem tendsto_of_upper_tests (A : Set (Set ℕ)) (hp : (p : Filter ℕ) ≤ atTop)
    (upper : ∀ P : Set ℕ,
      (∀ a ∈ A, R0.trace C a ∈ p → (a \ P).Finite) → inside C P ∈ p) :
    ∃ K, Tendsto (blocks A C) (p : Filter ℕ) (𝓝 K) := by
  let L : Set A := {a | R0.trace C a.val ∈ p}
  have ne : L.Nonempty := by
    by_contra h
    have empty := upper ∅ fun a ha hit => (h ⟨⟨a,ha⟩,hit⟩).elim
    obtain ⟨n,hn⟩ := Filter.nonempty_of_mem (show inside C ∅ ∈ (p : Filter ℕ) from empty)
    exact (C.nonempty n).not_subset_empty hn
  exact ⟨_,(blocks_tendsto_iff hp ne).2 ⟨fun P h => upper P (fun a ha => h ⟨a,ha⟩),
    fun _ h => h⟩⟩

end InfinitaryCombinatorics.TBE.PsiSpace

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Topology Cardinal Invariants BlockExtension TBE.PsiSpace

variable {A : Set (Set ℕ)} {f : CIndex → Set ℕ} {q : CIndex → Task}

/-- It suffices to pay all positive requests at the stage of their pair
(C,P). No later repetition, guessing of the final set of accepted members,
or uniform bound on the lengths of finite tests enters the proof. -/
theorem pseudocompact_of_paid (ha : ADFamily (A ∪ range f)) (hq : Function.Surjective q)
    (paid : ∀ i, Paid (fun _ _ => Set.univ) A q f i) :
    Pseudocompact (Exp (TBE.PsiSpace (A ∪ range f))) := by
  classical
  apply (hyperspace_iff ha.1).2
  intro C
  obtain ⟨p,hp,greedy⟩ := greedy_ultrafilter (fun i => R0.trace C (f i))
  have upper (P : Set ℕ) (passes : ∀ a ∈ A ∪ range f, R0.trace C a ∈ p → (a \ P).Finite) :
      inside C P ∈ p := by
    by_contra fail
    obtain ⟨i,eq⟩ := hq (C,P)
    have meet (F : Set CIndex) (sub : F ⊆ Iio i) (hf : F.Finite)
        (hit : ∀ j ∈ F, R0.trace C (f j) ∈ p) :
        ((blockUnion C (rows C Set.univ (f '' F)) \ P) ∩ f i).Infinite := by
      let J := rows C Set.univ (f '' F)
      have large : J ∈ p := by
        have h : ∀ᶠ n in (p : Filter ℕ), ∀ j ∈ F, n ∈ R0.trace C (f j) :=
          hf.eventually_all.2 hit
        filter_upwards [h] with n hn
        refine ⟨mem_univ _,?_⟩
        rintro _ ⟨j,hj,rfl⟩
        exact hn j hj
      have pos : ¬ InIdeal (before A f i) (blockUnion C J \ P) :=
        fun h => fail (upper_of_small_remainder hp passes large
          (ideal_grow (before_subset _ _ i) h))
      have step := (paid i).meets i le_rfl (f '' F)
        ((image_mono sub).trans subset_union_right) (hf.image f)
      rw [eq] at step
      exact step pos
    have accepts : R0.trace C (f i) ∈ p := by
      apply greedy i
      intro F sub hf hit
      have ht : (blockUnion C (rows C Set.univ (f '' F)) ∩ f i).Infinite :=
        by apply (meet F sub hf hit).mono; exact (fun _ h => ⟨h.1.1,h.2⟩)
      apply (infinite_trace_iff.mpr ht).mono
      exact (fun _ h => ⟨h.2,fun _ hj => h.1.2 _ (mem_image_of_mem _ hj)⟩)
    have small := passes _ (Or.inr (mem_range_self i)) accepts
    exact meet ∅ (empty_subset _) finite_empty (by simp)
      (small.subset (fun _ h => ⟨h.2,h.1.2⟩))
  obtain ⟨K,hK⟩ := tendsto_of_upper_tests _ hp upper
  exact ⟨K,cluster_iff_ultrafilter.mpr ⟨p,hp,hK⟩⟩

/-- Corral–Rodrigues, Theorem 5, with the size and the initial seed retained.
The input hypothesis is ap = c alone. -/
theorem pseudocompact_extension_of_ap_eq_c (hap : almostDisjointSeparationNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ Pseudocompact (Exp (TBE.PsiSpace D)) := by
  obtain ⟨q,hq⟩ := schedule
  obtain ⟨f,paid⟩ := recursion hap ha hc (fun _ _ => Set.univ) q
  obtain ⟨hm,he⟩ := BlockExtension.maximal ha hq paid
  exact ⟨_,subset_union_left,hm,he,pseudocompact_of_paid hm.1.2 hq paid⟩

/-- The original existence conclusion, with an explicit continuum-sized witness. -/
theorem pseudocompact_of_ap_eq_c (hap : almostDisjointSeparationNumber = 𝔠) :
    ∃ D : Set (Set ℕ), MAD D ∧ #D = 𝔠 ∧ Pseudocompact (Exp (TBE.PsiSpace D)) := by
  obtain ⟨A,ha,hc⟩ := countable_seed
  obtain ⟨D,_,hm,he,h⟩ := pseudocompact_extension_of_ap_eq_c hap ha
    ((le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum)
  exact ⟨D,hm,he,h⟩

end InfinitaryCombinatorics.MADTheory
