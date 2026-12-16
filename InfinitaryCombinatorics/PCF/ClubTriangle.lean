import InfinitaryCombinatorics.PCF.CutFiberTriangle

/-!
# Both normal projections of one thin relation
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def clubTriangle (P : Point δ → Set (Ideal (Point δ))) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) : Ideal (Point δ × Point δ) :=
  fiberTriangle P (cutFiberIdeal P hd hu)

theorem ClubReservoir.projections (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) :
    (clubTriangle P hd hu).pushforward Prod.fst = pressureIdeal P hd hu ∧
    (clubTriangle P hd hu).pushforward Prod.snd = (pointNS hd hu).localize E :=
  ⟨(fiberTriangle.fst w.toClubPressure _).trans (cutFiberIdeal.site P hd hu),w.law hd hu⟩

theorem ClubReservoir.normal_marginals (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) :
    IsNormalIdeal ((clubTriangle P hd hu).pushforward Prod.fst) ∧
    IsNormalIdeal ((clubTriangle P hd hu).pushforward Prod.snd) := by
  rw [(w.projections hd hu).1,(w.projections hd hu).2]
  exact ⟨w.normal hd hu,(pointNS_normal hd hu).localize E⟩

theorem ClubReservoir.proper_triangle (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) : (clubTriangle P hd hu).IsProper := by
  have hp := w.proper hd hu
  rw [← (w.projections hd hu).1] at hp
  exact hp

end InfinitaryCombinatorics.PCF
