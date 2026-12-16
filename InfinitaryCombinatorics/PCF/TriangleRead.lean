import InfinitaryCombinatorics.PCF.ProperFiberLift

/-!
# Exact true cofinalities on either projection of the two-coordinate carrier
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubReading.pair (h : ClubReading b) (hu : ℵ₀ < δ)
    {L : Ideal (Point δ × Point δ)} (hl : L.IsProper)
    (π : Point δ × Point δ → Point δ) :
    HasTrueCofinality (frame (b ∘ π) L) (length τ) ↔
      HasTrueCofinality (frame b (L.pushforward π)) (length τ) := by
  obtain ⟨B,hB⟩ := jech_9_5 h.regular h.prog
  have hp (j) : #(Point δ × Point δ) < b j := by
    have eq : #(Point δ × Point δ) = #(Point δ) := by
      simp only [mk_prod,Cardinal.lift_id,Point,mk_ord_toType,mul_eq_self hu.le]
    exact eq.trans_lt (h.prog j)
  exact (hB.readout_iff h.regular h.prog hp hl π).trans
    (hB.readout_iff h.regular h.prog h.prog (hl.pushforward π) id).symm

theorem ClubReservoir.triangle_source_read (w : ClubReservoir E P)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (h : ClubReading b) :
    HasTrueCofinality (frame (b ∘ Prod.snd) (clubTriangle P hd hu)) (length τ) ↔
      HasTrueCofinality (frame b ((pointNS hd hu).localize E)) (length τ) := by
  rw [h.pair hu (w.proper_triangle hd hu),(w.projections hd hu).2]

end InfinitaryCombinatorics.PCF
