import InfinitaryCombinatorics.PCF.ClubEscapePressure

/-!
# Fix the finite-row threshold before the global clubs and all outer laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem TracePlateau.contact_pressure (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hC : IsClub C)
    (hf : FiniteRowClub k μ) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hbad : ¬ OmegaOneClub k μ) :
    ∃ a ≥ d, ClubPressure E (HighContact k E a) := by
  classical
  by_contra hn
  have haux (n : ℕ) : ∃ D, IsClub D ∧
      ¬PcfProject.Stationary (clubSites (HighContact k E (max n d)) D) := by
    by_contra hno
    refine hn ⟨max n d,le_max_right _ _,fun _ _ hw => hw.1,
      fun _ _ h' => q.contact_cluster h (le_max_right _ _) h',fun D hD => ?_⟩
    exact Classical.byContradiction fun h' => hno ⟨D,hD,h'⟩
  choose D hD hns using haux
  obtain ⟨a,ha,hs⟩ := q.contact_many h hd hC hf he hbad (cut_countable_club hd h.uncountable hD)
  apply hns a
  rw [max_eq_left ha]
  refine stationary_mono ?_ hs
  rintro i ⟨U,hU⟩
  exact ⟨U,clubWindow_mono (iInter_subset D a) hU⟩

end InfinitaryCombinatorics.PCF
