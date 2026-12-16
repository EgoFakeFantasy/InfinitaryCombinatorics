import InfinitaryCombinatorics.PCF.PanelGap

/-!
# Prescribe both laws without mentioning the auxiliary smooth system
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
theorem CutRowData.joint_gap_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (ha : d ≤ a) (hp : 0 < a)
    (w : ClubPressure E (HighContact k E a))
    (hv : V.IsProper) (hs : (pointNS hd hu).Le J) (ht : (pointNS hd hu).Le V) :
    (∃ K : Ideal (CutFiber (HighContact k E a)), K.IsProper ∧
      (cutFiberIdeal (HighContact k E a) hd hu).Le K ∧
      K.pushforward CutFiber.site = J ∧ K.fubini CutFiber.law = V) ↔
      MarginalGate (panelGap k E a) J V := by
  rw [w.club_joint_iff hv hs ht,funext (h.contact_gap q hd ha hp)]

theorem CutRowData.joint_gap_ultra_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (ha : d ≤ a) (hp : 0 < a)
    (w : ClubPressure E (HighContact k E a))
    (hj : J.IsUltrafilterDual) (hv : V.IsUltrafilterDual) :
    (∃ K : Ideal (CutFiber (HighContact k E a)), K.IsUltrafilterDual ∧
      K.pushforward CutFiber.site = J ∧ K.fubini CutFiber.law = V) ↔
      ∀ T : Set (Point δ), V.Eventually T → J.Eventually (panelGap k E a T) := by
  rw [w.joint_ultra_iff hj hv,funext (h.contact_gap q hd ha hp)]

end InfinitaryCombinatorics.PCF
