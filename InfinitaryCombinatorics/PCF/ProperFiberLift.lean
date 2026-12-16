import InfinitaryCombinatorics.PCF.FubiniDemandExact

/-!
# Proper-law lift, with no disintegration assumption
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubReservoir.proper_source (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hv : V.IsProper) (he : ((pointNS hd hu).localize E).Le V) :
    ∃ K : Ideal (CutFiber P), K.IsProper ∧ (cutFiberIdeal P hd hu).Le K ∧
      (pressureIdeal P hd hu).Le (K.pushforward CutFiber.site) ∧
      K.fubini CutFiber.law = V := by
  rw [← w.law hd hu] at he
  have hz (x : CutFiber P) := (x.cut w.toClubPressure).ultra
  let K := sumDemand (cutFiberIdeal P hd hu) CutFiber.law V
  have h : (cutFiberIdeal P hd hu).Le K := sumDemand.above _ _ _
  exact ⟨K,sumDemand.proper_left hz hv he,h,
    cutFiberIdeal.site P hd hu ▸ Ideal.pushforward_mono h CutFiber.site,sumDemand.exact hz he⟩

theorem ClubReservoir.proper_source_triangle (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hv : V.IsProper) (he : ((pointNS hd hu).localize E).Le V) :
    ∃ L : Ideal (Point δ × Point δ), L.IsProper ∧ (clubTriangle P hd hu).Le L ∧
      L.pushforward Prod.snd = V ∧ (pressureIdeal P hd hu).Le (L.pushforward Prod.fst) := by
  obtain ⟨K,_,h,hh,hv'⟩ := w.proper_source hd hu hv he
  refine ⟨fiberTriangle P K,?_,fiberTriangle.mono h,hv',?_⟩
  · rw [← hv'] at hv
    exact hv
  rw [fiberTriangle.fst w.toClubPressure]
  exact hh

end InfinitaryCombinatorics.PCF
