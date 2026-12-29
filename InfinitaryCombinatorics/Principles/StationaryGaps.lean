import InfinitaryCombinatorics.Principles.ClubGapDescent

/-!
# Stationary guessing by open gaps

This is the intermediate form of the Soukup–Soukup argument.
It suffices to find one successful row for each test club.
-/
namespace InfinitaryCombinatorics
open Set Cardinal PCF Ordinal
universe u
variable {X K : Type u} [LinearOrder X] [WellFoundedLT X]
  [LinearOrder K] [WellFoundedLT K] {κ τ : Cardinal.{u}} {δ : X}

namespace WeakClubGuessing

variable {S : Set (Point τ)}

omit [WellFoundedLT X] in
/-- Failure on a row yields a club of indices at which the open
successor intervals avoid the target. Keep just those indices. -/
theorem refine_row (hk : κ.IsRegular) {f : Point κ → X}
    (hf : ClubEnumeration δ f) {E : Set X}
    (bad : ¬ Stationary {i | Gap f E i}) :
    ∃ g : Point κ → X, ClubEnumeration δ g ∧ range g ⊆ f '' {i | ¬ Gap f E i} := by
  obtain ⟨D,hD,miss⟩ := (PcfProject.not_stationary_iff_exists_club_avoids _).mp bad
  obtain ⟨g,hg,eq⟩ := hf.thin hk hD
  refine ⟨g,hg,eq.subset.trans (image_mono ?_)⟩
  exact fun i hi => miss i hi

theorem open_gaps (hk : κ.IsRegular) (hu : ℵ₀ < κ) (ht : τ.IsRegular) (lt : κ < τ)
    (hs : Stationary S) (hS : S ⊆ CofinalityPoints (Point τ) κ) :
    ∃ f : Point τ → Point κ → Point τ,
      (∀ δ ∈ S, ClubEnumeration δ (f δ)) ∧
      ∀ E, IsClub E → ∃ δ ∈ S, Stationary {i | Gap (f δ) E i} := by
  classical
  have : Nonempty (Point τ) := point_nonempty ht
  have : NoMaxOrder (Point κ) := Cardinal.noMaxOrder hu.le
  let Rows := {f : Point τ → Point κ → Point τ // ∀ δ ∈ S, ClubEnumeration δ (f δ)}
  choose! g hg using fun δ (hδ : δ ∈ S) =>
    ClubEnumeration.of_cofinality hu.le (hS hδ)
  let step (f g : Rows) := ∃ E, IsClub E ∧ ∀ δ ∈ S,
    range (g.val δ) ⊆ f.val δ '' {i | ¬ Gap (f.val δ) E i}
  by_contra! bad
  have next (f : Rows) : ∃ g, step f g := by
    obtain ⟨E,he,fail⟩ := bad f.val f.property
    choose! r hr ha using fun δ (hδ : δ ∈ S) =>
      refine_row hk (f.property δ hδ) (fail δ hδ)
    exact ⟨⟨r,hr⟩,E,he,ha⟩
  obtain ⟨F,hF⟩ := sequence (⟨g,hg⟩ : Rows) next
  choose E he ha using hF
  have co : Order.cof (Point τ) = τ := (cof_toType _).trans ht.cof_ord
  have all := omega_inter ((hu.trans lt).trans_eq co.symm) he
  obtain ⟨i⟩ := point_nonempty hk
  choose! a below bound using fun δ (hδ : δ ∈ S) =>
    bound_entries (hu.trans_eq (hS hδ).2.symm) (fun n => (F n).val δ)
      (fun n => (F n).property δ hδ) i
  obtain ⟨δ,hδ,y,hy,lo,hi,miss⟩ := missed_point hk ht lt hs below (F 0).property all
  exact miss (common_cut (f := fun n => (F n).val δ)
    (fun n => (F n).property δ hδ) (fun n => ha n δ hδ) hy
    (fun n => ⟨i,(bound δ hδ n).trans lo⟩) hi)

end WeakClubGuessing
end InfinitaryCombinatorics
