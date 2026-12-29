import InfinitaryCombinatorics.Principles.Stationary

/-!
# Monotone tests on club targets

One club must defeat every index in a small set. Both full-row and
tail tests use the same closure and localization arguments.
-/
namespace InfinitaryCombinatorics
open Set Cardinal SetIdeal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

def clubTestIdeal (hc : Order.cof X ≠ ℵ₀) (S : Set X) {H : X → Set X → Prop}
    (mono : ∀ δ, Monotone (H δ)) : SetIdeal X where
  Small A := ∃ E, IsClub E ∧ ∀ δ ∈ S, H δ E → ¬ A δ
  empty_small := ⟨univ,IsClub.univ,fun _ _ _ h => h⟩
  subset_small := by
    rintro A B ⟨E,hE,ha⟩ h
    exact ⟨E,hE,fun δ hδ test hb => ha δ hδ test (h δ hb)⟩
  union_small := by
    rintro A B ⟨E,hE,ha⟩ ⟨D,hD,hb⟩
    exact ⟨E ∩ D,hE.inter hc hD,fun δ hδ test h =>
      h.elim (ha δ hδ (mono δ inter_subset_left test))
        (hb δ hδ (mono δ inter_subset_right test))⟩

namespace clubTestIdeal
variable (hc : Order.cof X ≠ ℵ₀) {S T : Set X} {H : X → Set X → Prop}
  (mono : ∀ δ, Monotone (H δ))

theorem complete (S : Set X) :
    CompleteBelow (clubTestIdeal hc S mono) (Order.cof X) := by
  intro I hi f hf
  change ∀ i, ∃ E, IsClub E ∧ ∀ δ ∈ S, H δ E → δ ∉ f i at hf
  choose E hE he using hf
  refine ⟨⋂ i, E i,IsClub.iInter hc (Cardinal.lift_lt.mpr hi) hE,?_⟩
  intro δ hδ test h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact he i δ hδ (mono δ (iInter_subset E i) test) hi

theorem localize (S T : Set X) :
    (clubTestIdeal hc S mono).localize (· ∈ T) = clubTestIdeal hc (S ∩ T) mono := by
  apply PcfProject.Ideal.ext
  intro A
  constructor
  · rintro ⟨E,hE,h⟩
    exact ⟨E,hE,fun δ hδ test ha => h δ hδ.1 test ⟨ha,hδ.2⟩⟩
  rintro ⟨E,hE,h⟩
  exact ⟨E,hE,fun δ hδ test ha => h δ ⟨hδ,ha.2⟩ test ha.1⟩

theorem positive_iff_hits :
    Positive (clubTestIdeal hc S mono) T ↔ ∀ E, IsClub E → ∃ δ ∈ S ∩ T, H δ E := by
  constructor
  · intro hp E hE
    by_contra bad
    exact hp ⟨E,hE,fun δ hδ test ht => bad ⟨δ,⟨hδ,ht⟩,test⟩⟩
  rintro h ⟨E,hE,avoid⟩
  obtain ⟨δ,⟨hδ,ht⟩,test⟩ := h E hE
  exact avoid δ hδ test ht

variable (closed : ∀ δ ∈ S, ∀ E, IsClub E → H δ E → δ ∈ E)

include closed in
theorem positive_iff_stationary :
    Positive (clubTestIdeal hc S mono) T ↔
      ∀ E, IsClub E → Stationary {δ ∈ S ∩ T | H δ E} := by
  rw [positive_iff_hits]
  constructor
  · intro h E hE D hD
    obtain ⟨δ,hm,test⟩ := h _ (hE.inter hc hD)
    exact ⟨δ,⟨hm,mono δ inter_subset_left test⟩,
      closed δ hm.1 D hD (mono δ inter_subset_right test)⟩
  intro h E hE
  obtain ⟨δ,hm,_⟩ := h E hE univ IsClub.univ
  exact ⟨δ,hm⟩

include closed in
theorem proper_iff :
    (clubTestIdeal hc S mono).IsProper ↔
      ∀ E, IsClub E → Stationary {δ ∈ S | H δ E} := by
  change Positive (clubTestIdeal hc S mono) univ ↔ _
  simpa only [inter_univ] using positive_iff_stationary hc mono (T := univ) closed

include closed in
theorem contains_nonstationary (ht : PcfProject.Nonstationary T) :
    (clubTestIdeal hc S mono).Small (· ∈ T) := by
  obtain ⟨E,hE,hn⟩ := ht
  exact ⟨E,hE,fun δ hδ test => hn δ (closed δ hδ E hE test)⟩

end clubTestIdeal
end InfinitaryCombinatorics
