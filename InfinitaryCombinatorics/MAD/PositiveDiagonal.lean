import InfinitaryCombinatorics.MAD.Tight
import InfinitaryCombinatorics.Bridges.TopologyByExample.MAD

/-! Positive pseudointersections before maximality. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A B : Set (Set ℕ)} {s : Set ℕ}

open TBE.MADSlicing

theorem ideal_traces_finite (ha : ADFamily A) (hs : InIdeal A s) : (traces A s).Finite := by
  obtain ⟨F,hf,hF,he⟩ := hs
  apply hf.subset
  rintro a ⟨ham,hi⟩
  by_contra hn
  have h := finite_inter_sUnion (TBE.ad_iff.mpr ha) hf hF ham hn
  rw [sUnion_eq_biUnion] at h
  apply hi
  apply (he.union h).subset
  intro x hx
  by_cases e : x ∈ ⋃ b ∈ F, b
  · exact Or.inr ⟨hx.2,e⟩
  · exact Or.inl ⟨hx.1,e⟩

theorem positive_diff {t : Set ℕ} (hs : ¬ InIdeal A s) (ht : InIdeal A t) :
    ¬ InIdeal A (s \ t) := by
  intro h
  apply hs
  apply (h.union ht).mono
  exact fun _ hx => or_iff_not_imp_right.mpr fun hn => ⟨hx,hn⟩

theorem orthogonal_positive (hs : s.Infinite) (ho : s ∈ Orthogonal A) :
    ¬ InIdeal A s := by
  intro h
  exact hs (by simpa using (orthogonal_generated_iff.mpr ho) s h)

theorem diagonal_infinite {Q : ℕ → Set ℕ} (hQ : Antitone Q) (hi : ∀ n, (Q n).Infinite) :
    ∃ b : Set ℕ, b.Infinite ∧ ∀ n, AlmostSubset b (Q n) := by
  obtain ⟨b,hb,h⟩ := exists_almostSubset_meeting_infinite hQ
    (K := fun _ => Set.univ) (fun _ n => by simpa using hi n)
  exact ⟨b,by simpa using h 0,hb⟩

theorem positive_diagonal (ha : ADFamily A) {Q : ℕ → Set ℕ} (hQ : Antitone Q)
    (h : ∀ n, ¬ InIdeal A (Q n)) :
    ∃ b : Set ℕ, ¬ InIdeal A b ∧ ∀ n, AlmostSubset b (Q n) := by
  classical
  let F := ⋂ n, traces A (Q n)
  by_cases hf : F.Infinite
  · let e := hf.natEmbedding F
    obtain ⟨b,hb,hi⟩ := exists_almostSubset_meeting_infinite hQ
      (K := fun k => (e k).val) (fun k n => by
        rw [inter_comm]
        exact (mem_iInter.mp (e k).property n).2)
    refine ⟨b,fun hj => ?_,hb⟩
    apply (infinite_range_of_injective (f := fun k => (e k).val)
      (Subtype.val_injective.comp e.injective))
    apply (ideal_traces_finite ha hj).subset
    rintro _ ⟨k,rfl⟩
    exact ⟨(mem_iInter.mp (e k).property 0).1,by rw [inter_comm]; exact hi k⟩
  have hF : InIdeal A (⋃₀ F) := ⟨F,not_infinite.mp hf,
    fun _ hx => (mem_iInter.mp hx 0).1,by rw [sUnion_eq_biUnion]; exact .refl _⟩
  let T (n : ℕ) := Q n \ ⋃₀ F
  obtain ⟨b,hb,he⟩ := diagonal_infinite (Q := T)
    (fun _ _ h' => diff_subset_diff_left (hQ h'))
    (fun n hf => positive_diff (h n) hF (inIdeal_of_finite _ hf))
  have hq (n) := (he n).trans (almostSubset_of_subset (show T n ⊆ Q n from diff_subset))
  refine ⟨b,orthogonal_positive hb (fun a ham => ?_),hq⟩
  apply not_infinite.mp
  intro hi
  have mem : a ∈ F := mem_iInter.mpr fun n => ⟨ham,
    (show AlmostSubset (b ∩ a) (Q n ∩ a) from
      (hq n).subset fun _ hx => ⟨hx.1.1,fun h' => hx.2 ⟨h',hx.1.2⟩⟩).infinite hi⟩
  exact hi ((he 0).subset fun _ hx => ⟨hx.1,fun h' => h'.2 ⟨a,mem,hx.2⟩⟩)

end InfinitaryCombinatorics.MADTheory
