import InfinitaryCombinatorics.PCF.ClubTriangle

/-!
# Exact prescribed marginals, separately in both directions
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubReservoir.source_triangle (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hv : V.IsUltrafilterDual)
    (he : ((pointNS hd hu).localize E).Le V) :
    ∃ L : Ideal (Point δ × Point δ), L.IsUltrafilterDual ∧ (clubTriangle P hd hu).Le L ∧
      L.pushforward Prod.snd = V ∧ (pressureIdeal P hd hu).Le (L.pushforward Prod.fst) := by
  obtain ⟨K,hK,h,hh,hv'⟩ := w.lift_source hd hu hv he
  refine ⟨_,fiberTriangle.ultra w.toClubPressure hK,fiberTriangle.mono h,hv',?_⟩
  rw [fiberTriangle.fst w.toClubPressure]
  exact hh

theorem ClubReservoir.site_triangle (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hv : U.IsUltrafilterDual)
    (he : (pressureIdeal P hd hu).Le U) :
    ∃ L : Ideal (Point δ × Point δ), L.IsUltrafilterDual ∧ (clubTriangle P hd hu).Le L ∧
      L.pushforward Prod.fst = U ∧ ((pointNS hd hu).localize E).Le (L.pushforward Prod.snd) := by
  let F (x : CutFiber P) := Ideal.excludePoint x.site
  have hF (x) : (F x).IsUltrafilterDual := Ideal.excludePoint_isUltrafilterDual _
  have hf : (cutFiberIdeal P hd hu).fubini F = pressureIdeal P hd hu := by
    rw [← cutFiberIdeal.site P hd hu]
    refine Ideal.ext fun S => ⟨?_,?_⟩
    · intro h
      exact (cutFiberIdeal P hd hu).subset_small h fun _ hi hn => hn hi
    intro h
    exact (cutFiberIdeal P hd hu).subset_small h fun _ hi => not_not.mp hi
  rw [← hf] at he
  obtain ⟨K,hK,h,hx⟩ := sumDemand.lift hF hv he
  refine ⟨_,fiberTriangle.ultra w.toClubPressure hK,fiberTriangle.mono h,?_,?_⟩
  · rw [fiberTriangle.fst w.toClubPressure,← hx]
    refine Ideal.ext fun S => ⟨?_,?_⟩
    · intro hs
      exact K.subset_small hs fun _ hi => not_not.mp hi
    intro hs
    exact K.subset_small hs fun _ hi hn => hn hi
  rw [← (w.projections hd hu).2]
  exact Ideal.pushforward_mono (fiberTriangle.mono h) _

end InfinitaryCombinatorics.PCF
