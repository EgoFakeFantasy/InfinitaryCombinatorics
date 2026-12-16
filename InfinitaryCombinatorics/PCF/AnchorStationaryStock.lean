import InfinitaryCombinatorics.PCF.AnchorStock

/-!
# A uniform threshold on stationarily many independent anchors
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem TracePlateau.stock (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hc : IsClub C) (hd : δ.IsRegular)
    (hf : FiniteRowClub k μ) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hbad : ¬ OmegaOneClub k μ) :
    ∃ a ≥ d, PcfProject.Stationary (anchorStock k μ G E a) := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  by_contra hn
  have aux (n : ℕ) : ∃ D, IsClub D ∧ ∀ p ∈ D, p ∉ anchorStock k μ G E (max n d) := by
    apply (not_stationary_iff_exists_club_avoids _).mp
    exact fun hs => hn ⟨_,le_max_right n d,hs⟩
  choose D hD hw using aux
  have hS := stationary_inter_isClub hco q.stationary (cut_countable_club hd h.uncountable hD)
  obtain ⟨p,hp,a,ha,hs⟩ := (q.restrict hS inter_subset_left).shared_anchor h hc hd hf he hbad
  refine hw a p (mem_iInter.mp hp.2 a) ⟨hp.1,?_⟩
  rw [max_eq_left ha]
  exact stationary_mono (fun _ hi => SharedCutAnchor.enlarge hi inter_subset_left) hs

end InfinitaryCombinatorics.PCF
