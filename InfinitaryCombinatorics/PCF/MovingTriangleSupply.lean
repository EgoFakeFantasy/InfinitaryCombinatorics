import InfinitaryCombinatorics.PCF.MovingTriangle

/-!
# Realizing all signed tests on the same law, before or after an ultra extension
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubReservoir.moving (w : ClubReservoir E (HighContact k E a))
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    {L : Ideal (Point δ × Point δ)} (hl : L.IsProper)
    (he : (clubTriangle (HighContact k E a) hd h.uncountable).Le L)
    (hv : L.pushforward Prod.snd = V) : MovingTriangle k G E a V L :=
  ⟨hl,hv,fun g => he _ (w.triangle_tail hd h.uncountable g),
    fun b hb => he _ (h.triangle_terminal hd a E b hb),
    fun r hr b hb => he _ (h.triangle_pure hd E r hr b hb)⟩

theorem ClubReservoir.moving_source (w : ClubReservoir E (HighContact k E a))
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hv : V.IsProper)
    (he : ((pointNS hd h.uncountable).localize E).Le V) :
    ∃ L, MovingTriangle k G E a V L ∧
      (pressureIdeal (HighContact k E a) hd h.uncountable).Le (L.pushforward Prod.fst) := by
  obtain ⟨L,hl,hs,hv',ht⟩ := w.proper_source_triangle hd h.uncountable hv he
  exact ⟨L,w.moving h hd hl hs hv',ht⟩

theorem ClubReservoir.moving_ultra (w : ClubReservoir E (HighContact k E a))
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hv : V.IsUltrafilterDual)
    (he : ((pointNS hd h.uncountable).localize E).Le V) :
    ∃ L : Ideal (Point δ × Point δ), L.IsUltrafilterDual ∧ MovingTriangle k G E a V L ∧
      (pressureIdeal (HighContact k E a) hd h.uncountable).Le (L.pushforward Prod.fst) := by
  obtain ⟨L,hl,hs,hv',ht⟩ := w.source_triangle hd h.uncountable hv he
  exact ⟨L,hl,w.moving h hd hl.1 hs hv',ht⟩

end InfinitaryCombinatorics.PCF
