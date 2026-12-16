import InfinitaryCombinatorics.PCF.ClubReading

/-!
# The maximum over a closed family is an actual ultrafilter reading
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def ClubScores (b : Point δ → Cardinal.{u}) (𝒜 : Set (Ideal (Point δ))) :
    Set Cardinal.{u} := {τ | ∃ U ∈ 𝒜, HasTrueCofinality (frame b U) (length τ)}

theorem ClubReading.greatest (h : ClubReading b) (hne : 𝒜.Nonempty)
    (hv : ∀ V ∈ 𝒜, V.IsUltrafilterDual)
    (hc : ∀ V, LawCluster 𝒜 V → V ∈ 𝒜) :
    ∃ τ, IsGreatest (ClubScores b 𝒜) τ := by
  obtain ⟨D,hD⟩ := hne
  obtain ⟨σ,_,hs⟩ := h.realize (hv D hD)
  let Y := ClubScores b 𝒜
  let G (q : Y) := {U ∈ 𝒜 | ∃ ν, q.val ≤ ν ∧ HasTrueCofinality (frame b U) (length ν)}
  have hg (q : Y) : ∃ U ∈ G q, U.IsUltrafilterDual := by
    obtain ⟨U,hU,ht⟩ := q.property
    exact ⟨U,⟨hU,_,le_rfl,ht⟩,hv _ hU⟩
  have hall {p q : Y} (hp : p ≤ q) : G q ⊆ G p := by
    rintro U ⟨hU,ν,hq,ht⟩
    exact ⟨hU,ν,le_trans hp hq,ht⟩
  have hd (p q : Y) : ∃ t, G t ⊆ G p ∧ G t ⊆ G q :=
    ⟨max p q,hall (le_max_left _ _),hall (le_max_right _ _)⟩
  have hσ : σ ∈ Y := ⟨D,hD,hs⟩
  obtain ⟨U,hU⟩ := law_cluster_of_directed ⟨⟨σ,hσ⟩⟩ hg hd
  have hu := hc U ((hU ⟨σ,hσ⟩).enlarge (fun _ hw => hw.1))
  obtain ⟨τ,_,ht⟩ := h.realize (hv U hu)
  exact ⟨τ,⟨U,hu,ht⟩,fun ν hn => h.closed_above (hU ⟨ν,hn⟩)
    (fun _ hw => hv _ hw.1) (fun _ hw => hw.2) ht⟩

end InfinitaryCombinatorics.PCF
