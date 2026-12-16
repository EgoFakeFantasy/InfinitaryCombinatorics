import InfinitaryCombinatorics.PCF.CutJointClub

/-!
# A simultaneous lift test entirely in finite original rows and explicit tails
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
theorem CutRowData.panel_joint_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (ha : d ≤ a) (hp : 0 < a)
    (w : ClubPressure E (HighContact k E a))
    (hv : V.IsProper) (hs : (pointNS hd hu).Le J) (ht : (pointNS hd hu).Le V) :
    (∃ K : Ideal (CutFiber (HighContact k E a)), K.IsProper ∧
      (cutFiberIdeal (HighContact k E a) hd hu).Le K ∧
      K.pushforward CutFiber.site = J ∧ K.fubini CutFiber.law = V) ↔
      MarginalGate (panelFront E (missesHats k G) a) J V := by
  rw [w.club_joint_iff hv hs ht,funext (h.contact_sites q hd ha hp)]

theorem CutRowData.panel_ultra_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (ha : d ≤ a) (hp : 0 < a)
    (w : ClubPressure E (HighContact k E a))
    (hj : J.IsUltrafilterDual) (hv : V.IsUltrafilterDual) :
    (∃ K : Ideal (CutFiber (HighContact k E a)), K.IsUltrafilterDual ∧
      K.pushforward CutFiber.site = J ∧ K.fubini CutFiber.law = V) ↔
      ∀ T : Set (Point δ), V.Eventually T →
        J.Eventually (panelFront E (missesHats k G) a T) := by
  rw [w.joint_ultra_iff hj hv,funext (h.contact_sites q hd ha hp)]

theorem CutRowData.panel_front_stationary (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (ha : d ≤ a) (hp : 0 < a)
    (w : ClubReservoir E (HighContact k E a))
    (he : T ⊆ E) (ht : PcfProject.Stationary T) :
    PcfProject.Stationary (panelFront E (missesHats k G) a T) := by
  rw [← h.contact_sites q hd ha hp]
  exact w.full T he ht

end InfinitaryCombinatorics.PCF
