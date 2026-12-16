import InfinitaryCombinatorics.PCF.ClubContact

/-!
# Closure of the original high-law locus under ultrafilter clustering
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem TracePlateau.contact_cluster (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (ha : d ≤ a)
    (hc : LawCluster (HighContact k E a i) U) :
    U ∈ HighContact k E a i := by
  obtain ⟨V,hV⟩ := hc.has_law
  have hu := hc.cut (C := E) (i := i) fun _ hw => hw.1
  obtain ⟨τ,_,ht⟩ := (h.reading 0).realize hc.ultra
  have hv (W) (hw : W ∈ HighContact k E a i) := hw.1.ultra
  refine ⟨hu,hV.2.1,τ,ht,Order.succ_le_iff.mp
    ((h.reading 0).closed_above hc hv ?_ ht),?_⟩
  · rintro W ⟨_,_,ρ,hw,hh,_⟩
    exact ⟨ρ,Order.succ_le_of_lt hh,hw⟩
  intro n hn
  obtain ⟨ν,_,hm⟩ := (h.reading (n+1)).realize hc.ultra
  refine ⟨ν,q.pure_le_terminal h.aleph h.size h.system hu ht (ha.trans hn) hm,hm,
    (h.reading (n+1)).closed_above hc hv ?_ hm⟩
  rintro W ⟨_,_,σ,_,_,hw⟩
  obtain ⟨ρ,_,hp,hq⟩ := hw n hn
  exact ⟨ρ,hq,hp⟩

end InfinitaryCombinatorics.PCF
