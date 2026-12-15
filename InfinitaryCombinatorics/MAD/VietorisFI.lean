import InfinitaryCombinatorics.MAD.VietorisTrace
import InfinitaryCombinatorics.MAD.SplitCofinality

/-!
# From fin-intersection to pseudocompactness

Corral–Rodrigues, *Fin-intersecting MAD families*, arXiv:2212.01484v2,
Lemma 9, Proposition 10 and Corollary 12. Theorem 11 is already available
as `R0.finIntersecting_of_card_lt`. We keep the original retained traces.
-/

namespace InfinitaryCombinatorics
open Set Cardinal Filter Topology

/-- Extend a family with infinite finite intersections to a free ultrafilter.
The empty family is allowed. -/
theorem centered_free_extension {T : Set (Set ℕ)} (h : R0.Centered T) :
    ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop ∧ ∀ s ∈ T, s ∈ p := by
  have hn : (generate T ⊓ (atTop : Filter ℕ)).NeBot := by
    apply inf_neBot_iff_frequently_left.mpr
    intro P hP
    obtain ⟨F,hs,hf,he⟩ := mem_generate_iff.mp hP
    apply Nat.frequently_atTop_iff_infinite.mpr
    refine Infinite.mono he ?_
    rw [sInter_eq_biInter]
    rcases F.eq_empty_or_nonempty with rfl|hne
    · simpa using (infinite_univ : (Set.univ : Set ℕ).Infinite)
    · exact h F hs hf hne
  obtain ⟨p,hp⟩ := Filter.exists_ultrafilter_iff.mpr hn
  exact ⟨p,(le_inf_iff.mp hp).2,fun _ hs => le_generate_iff.mp (le_inf_iff.mp hp).1 hs⟩

namespace MADTheory
open TBE.PsiSpace
variable {A : Set (Set ℕ)} {C : FinSequence ℕ} {I a : Set ℕ}

/-- The block union over a set of indices. -/
def blockUnion (C : FinSequence ℕ) (I : Set ℕ) := ⋃ n ∈ I, C.block n

theorem blockUnion_mono {I J : Set ℕ} (C : FinSequence ℕ) (h : I ⊆ J) :
    blockUnion C I ⊆ blockUnion C J := by
  intro k hk
  obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp hk
  exact mem_iUnion₂.mpr ⟨i,h hi,hm⟩

theorem infinite_trace_iff :
    (I ∩ R0.trace C a).Infinite ↔ (blockUnion C I ∩ a).Infinite := by
  constructor
  · intro h hf
    obtain ⟨n,⟨hn,x,hx,hb⟩,hd⟩ :=
      ((Nat.frequently_atTop_iff_infinite.mpr h).and_eventually (blocks_avoid C hf)).exists
    exact disjoint_left.mp hd hb ⟨mem_iUnion₂.mpr ⟨n,hn,hb⟩,hx⟩
  · intro h hf
    apply h
    apply (hf.biUnion fun n _ => C.finite n).subset
    rintro x ⟨hx,ha⟩
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,⟨hi,x,ha,hm⟩,hm⟩

theorem blockUnion_infinite (C : FinSequence ℕ) (hi : I.Infinite) :
    (blockUnion C I).Infinite := by
  intro hf
  obtain ⟨n,hn,hd⟩ :=
    ((Nat.frequently_atTop_iff_infinite.mpr hi).and_eventually (blocks_avoid C hf)).exists
  obtain ⟨x,hx⟩ := C.nonempty n
  exact disjoint_left.mp hd hx (mem_iUnion₂.mpr ⟨n,hn,hx⟩)

/-- Lemma 9: even an almost-covered block union supplies a thinning
on which all the retained traces are cofinite. -/
theorem thin_covered_blocks (hA : ADFamily A) (hi : I.Infinite)
    (hh : InIdeal A (blockUnion C I)) :
    ∃ J ⊆ I, J.Infinite ∧ R0.Centered (R0.retainedTraces C A J) := by
  have hsmall := (ideal_traces_finite hA hh).image (R0.trace C)
  obtain ⟨J,hj,hji,ht⟩ := thin_tests hi
    ((Cardinal.le_aleph0_iff_set_countable.mpr hsmall.countable).trans_lt
      aleph0_lt_splittingNumber)
  refine ⟨J,hj,hji,R0.centered_of_cofinite hji ?_⟩
  rintro _ ⟨ht',a,ha,rfl⟩
  have hm : a ∈ traces A (blockUnion C I) :=
    ⟨ha,infinite_trace_iff.mp (ht'.mono (inter_subset_inter hj Subset.rfl))⟩
  have hf : (J \ R0.trace C a).Finite :=
    not_infinite.mp fun he => ht _ (mem_image_of_mem _ hm) ⟨ht',he⟩
  simpa [diff_inter] using hf

end MADTheory

namespace TBE.PsiSpace
open MADTheory
variable {A : Set (Set ℕ)} {C : FinSequence ℕ} {I : Set ℕ}

/-- Added points hit infinitely often on the retained index set. -/
def recurrent (A : Set (Set ℕ)) (C : FinSequence ℕ) (I : Set ℕ) : Set A :=
  {a | (I ∩ R0.trace C a.val).Infinite}

theorem recurrent_nonempty (hm : MAD A) (C : FinSequence ℕ) (hi : I.Infinite) :
    (recurrent A C I).Nonempty := by
  obtain ⟨a,ha,h⟩ := hm.2 _ (blockUnion_infinite C hi)
  exact ⟨⟨a,ha⟩,infinite_trace_iff.mpr h⟩

/-- Maximality alone discharges every upper test on the retained indices. -/
theorem upper_of_recurrent (hm : MAD A) {P : Set ℕ}
    (hP : ∀ a ∈ recurrent A C I, (a.val \ P).Finite) :
    AlmostSubset I (inside C P) := by
  by_contra h
  have hb : (I \ inside C P).Infinite := h
  have ho : (blockUnion C I \ P).Infinite := by
    intro hf
    obtain ⟨n,⟨hi,hn⟩,hd⟩ :=
      ((Nat.frequently_atTop_iff_infinite.mpr hb).and_eventually (blocks_avoid C hf)).exists
    apply hn
    intro x hx
    exact not_not.mp fun he => disjoint_left.mp hd hx ⟨mem_iUnion₂.mpr ⟨n,hi,hx⟩,he⟩
  obtain ⟨a,ha,hi⟩ := hm.2 _ ho
  have ht : (⟨a,ha⟩ : A) ∈ recurrent A C I :=
    infinite_trace_iff.mpr (by apply hi.mono; exact fun _ h' => ⟨h'.1.1,h'.2⟩)
  exact hi ((hP _ ht).subset fun _ h' => ⟨h'.2,h'.1.2⟩)

/-- Proposition 10 with a prescribed witness to fin-intersection: this
specific set of recurrent branches is a cluster point. -/
theorem recurrent_cluster (hm : MAD A) (hi : I.Infinite)
    (hc : R0.Centered (R0.retainedTraces C A I)) :
    MapClusterPt (branches (recurrent A C I) (recurrent_nonempty hm C hi))
      atTop (blocks A C) := by
  obtain ⟨p,hp,ht⟩ := centered_free_extension hc
  have he (a) (ha : a ∈ recurrent A C I) : I ∩ R0.trace C a.val ∈ (p : Filter ℕ) :=
    ht _ ⟨ha,a.val,a.property,rfl⟩
  obtain ⟨a,ha⟩ := recurrent_nonempty hm C hi
  refine cluster_iff_ultrafilter.2 ⟨p,hp,(blocks_tendsto_iff hp _).2 ⟨?_,?_⟩⟩
  · intro P hP
    obtain ⟨N,hN⟩ := almostSubset_iff_eventually.mp (upper_of_recurrent hm hP)
    change ∀ᶠ n in (p : Filter ℕ), n ∈ inside C P
    filter_upwards [(eventually_ge_atTop N).filter_mono hp,he a ha] with n hn h
    exact hN _ hn h.1
  · exact fun b hb => mem_of_superset (he b hb) inter_subset_right

theorem hyperspace_of_finIntersecting (hm : MAD A) (hf : R0.FinIntersecting A) :
    Pseudocompact (Exp (PsiSpace A)) := by
  apply (hyperspace_iff hm.1.2.1).2
  intro C
  obtain ⟨I,hi,hc⟩ := hf C
  exact ⟨_,recurrent_cluster hm hi hc⟩

/-- Corollary 12, retaining the cardinality of the witness. -/
theorem hyperspace_of_a_lt_s (h : almostDisjointnessNumber < R0.splittingNumber) :
    ∃ A : Set (Set ℕ), MAD A ∧ #A = almostDisjointnessNumber ∧
      R0.FinIntersecting A ∧ Pseudocompact (Exp (PsiSpace A)) := by
  obtain ⟨A,hm,he⟩ := exists_minimum_mad_nat
  have hf := R0.finIntersecting_of_card_lt A (he.trans_lt h)
  exact ⟨A,hm,he,hf,hyperspace_of_finIntersecting hm hf⟩

end TBE.PsiSpace
end InfinitaryCombinatorics
