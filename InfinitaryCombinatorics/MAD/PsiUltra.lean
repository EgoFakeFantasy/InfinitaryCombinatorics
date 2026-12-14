import InfinitaryCombinatorics.MAD.OmegaStar
import InfinitaryCombinatorics.MAD.VietorisTrace

/-!
# Simultaneous p-limits in Ψ

Corral–Rodrigues, arXiv:2309.03405v2, Proposition 13, Corollary 14
and Proposition 15. A dense test set is obtained separately for each
row; a *single* free ultrafilter must then meet all of them.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set Cardinal Topology Filter MADTheory

variable {A : Set (Set ℕ)} {p : FreeUltra}

theorem simultaneous_iff (ha : ∀ a ∈ A, a.Infinite) (S : Set FreeUltra) :
    SimultaneousPseudo (ℕ → ℕ) S (PsiSpace A) ↔ ∃ p ∈ S, PPseudocompact p (PsiSpace A) :=
  simultaneous_iff_some_p (denseRange_nat ha) isOpen_singleton_nat S

theorem simultaneous_exp_iff (ha : ∀ a ∈ A, a.Infinite) (S : Set FreeUltra) :
    SimultaneousPseudo (ℕ → ℕ) S (PsiSpace A) ↔
      ∃ p ∈ S, PPseudocompact p (Exp (PsiSpace A)) := by
  simp_rw [Exp.pPseudo_iff]
  exact simultaneous_iff ha S

theorem simultaneous_singleton_iff (ha : ∀ a ∈ A, a.Infinite) :
    SimultaneousPseudo (ℕ → ℕ) {p} (PsiSpace A) ↔ PPseudocompact p (Exp (PsiSpace A)) := by
  simp [simultaneous_exp_iff ha]

/-- A constant or injectively captured piece of a row. -/
def rowTest (A : Set (Set ℕ)) (f : ℕ → ℕ) : Set (Set ℕ) :=
  {B | B.Infinite ∧ ((∃ k, ∀ n ∈ B, f n = k) ∨
    (InjOn f B ∧ ∃ a ∈ A, f '' B ⊆ a))}

/-- A maximal family gives a dense test for every function, not just
selectors of pairwise disjoint finite blocks. -/
theorem rowTest_dense (ha : MAD A) (f : ℕ → ℕ) : ModFinDense (rowTest A f) := by
  classical
  refine ⟨fun _ h => h.1,fun C hc => ?_⟩
  by_cases h : (f '' C).Infinite
  · obtain ⟨a,hA,hi⟩ := ha.2 _ h
    have hs : SurjOn f C (f '' C ∩ a) := inter_subset_left
    obtain ⟨B,hB,hf,he⟩ := hs.exists_subset_injOn_image_eq
    refine ⟨B,⟨?_,Or.inr ⟨hf,a,hA,he ▸ ?_⟩⟩,almostSubset_of_subset hB⟩
    · exact fun hb => hi (he ▸ hb.image f)
    · exact inter_subset_right
  · have hh : ∃ k ∈ f '' C, (C ∩ f ⁻¹' {k}).Infinite := by
      by_contra hn
      have hb := (not_infinite.mp h).biUnion (fun k hk =>
        not_infinite.mp (fun hi => hn ⟨k,hk,hi⟩))
      exact hc (hb.subset fun n hn =>
        mem_iUnion₂.mpr ⟨f n,mem_image_of_mem _ hn,hn,rfl⟩)
    obtain ⟨k,_,hk⟩ := hh
    exact ⟨_,⟨hk,Or.inl ⟨k,fun _ hn => hn.2⟩⟩,almostSubset_of_subset inter_subset_left⟩

theorem rowTest_limit {f : ℕ → ℕ} {B : Set ℕ} (hb : B ∈ rowTest A f) (hp : B ∈ p.val) :
    ∃ x : PsiSpace A, Tendsto (nat ∘ f) (p.val : Filter ℕ) (𝓝 x) := by
  rcases hb.2 with ⟨k,hk⟩ | ⟨hf,a,ha,hs⟩
  · refine ⟨nat k,tendsto_nhds.mpr fun U _ hu => ?_⟩
    filter_upwards [show ∀ᶠ n in (p.val : Filter ℕ), n ∈ B from hp] with n hn
    change nat (f n) ∈ U
    exact (hk n hn).symm ▸ hu
  · refine ⟨point ⟨a,ha⟩, fun U hu => ?_⟩
    obtain ⟨F,hF⟩ := mem_nhds_point_iff.mp hu
    have hh : (B ∩ f ⁻¹' (F : Set ℕ)).Finite :=
      (finite_image_iff (hf.mono inter_subset_left)).mp
        (F.finite_toSet.subset (image_subset_iff.mpr inter_subset_right))
    change ∀ᶠ n in (p.val : Filter ℕ), nat (f n) ∈ U
    filter_upwards [show ∀ᶠ n in (p.val : Filter ℕ), n ∈ B from hp,
      hh.eventually_cofinite_notMem.filter_mono (p.property.trans Nat.cofinite_eq_atTop.ge)]
      with n hn he
    exact hF (inl_mem_basic_iff.mpr ⟨hs (mem_image_of_mem _ hn), fun h => he ⟨hn,h⟩⟩)

/-- Proposition 15: every array indexed below the actual Novák number. -/
theorem simultaneous_of_lt_novak {ι : Type} (ha : MAD A) (h : #ι < novakOmegaStar) :
    SimultaneousPseudo ι Set.univ (PsiSpace A) := by
  intro V hv
  choose f hf using fun i n =>
    (denseRange_nat ha.1.2.1).exists_mem_open (hv i n).1 (hv i n).2
  obtain ⟨q,hq⟩ := modFinFA_iff_ultra.mp (modFinFA_iff_lt_novak.mpr h)
    (fun i => rowTest A (f i)) (fun _ => rowTest_dense ha _)
  refine ⟨q,mem_univ _,fun i => ?_⟩
  obtain ⟨B,hB,he⟩ := hq i
  obtain ⟨x,hx⟩ := rowTest_limit (p := q) hB he
  exact ⟨x,OpenPLimit.of_selection (hf i) hx⟩

end InfinitaryCombinatorics.TBE.PsiSpace
