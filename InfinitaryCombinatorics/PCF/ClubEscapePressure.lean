import InfinitaryCombinatorics.PCF.ClubAnchorRefinement

/-!
# Survival under any single club thinning of the original source
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem TracePlateau.contact_many (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hC : IsClub C)
    (hf : FiniteRowClub k μ) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hbad : ¬ OmegaOneClub k μ) (hD : IsClub D) :
    ∃ a ≥ d, PcfProject.Stationary (clubSites (HighContact k E a) D) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  have hS := q.restrict (stationary_inter_isClub hco q.stationary hD) inter_subset_left
  obtain ⟨a,H,hs,_,hc,hw⟩ := hS.shared_family h hd hC hf he hbad
  refine ⟨max a d,le_max_right _ _,stationary_mono ?_ hs⟩
  intro i hi
  obtain ⟨X,hX,_,hl,hv⟩ := hw {i} (singleton_subset_iff.mpr hi)
    (singleton_nonempty i) (countable_singleton i)
  obtain ⟨U,hU⟩ := prefix_cut_exists (hl (mem_singleton i))
  refine ⟨U,HighContact.mono (le_max_left a d) ⟨hU.enlarge (hX.trans inter_subset_left),
    hc i hi,hv i (mem_singleton i) U hU⟩,?_⟩
  exact U.eventually_mono hU.sites fun _ h' => (hX h'.1).2

end InfinitaryCombinatorics.PCF
