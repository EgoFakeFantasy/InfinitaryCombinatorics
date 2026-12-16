import InfinitaryCombinatorics.PCF.CutJointExact

/-!
# The exact joint lift retains the original club base whenever its marginals do
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
theorem cutFiberIdeal.le_of_sides
    (hs : (pointNS hd hu).Le (K.pushforward CutFiber.site))
    (ht : (pointNS hd hu).Le (K.fubini CutFiber.law)) :
    (cutFiberIdeal P hd hu).Le K := by
  rintro A ⟨D,hD,hh⟩
  have hns : (pointNS hd hu).Eventually D := ⟨D,hD,fun _ hj hn => hn hj⟩
  have hl : K.Eventually (fun x => x.site ∈ D) := hs _ hns
  have hr : K.Eventually (fun x => x.law.Eventually D) := ht _ hns
  exact K.subset_small (K.eventually_and hl hr) fun x hx hf => hh x hf hx

theorem ClubPressure.club_joint_iff (w : ClubPressure E P) (hv : V.IsProper)
    (hs : (pointNS hd hu).Le J) (ht : (pointNS hd hu).Le V) :
    (∃ K : Ideal (CutFiber P), K.IsProper ∧ (cutFiberIdeal P hd hu).Le K ∧
      K.pushforward CutFiber.site = J ∧ K.fubini CutFiber.law = V) ↔
      MarginalGate (clubSites P) J V := by
  refine ⟨fun ⟨_,_,_,h₁,h₂⟩ => MarginalGate.necessary w h₁ h₂,fun g => ?_⟩
  obtain ⟨K,hK,h₁,h₂⟩ := (w.joint_iff hv).mpr g
  exact ⟨K,hK,cutFiberIdeal.le_of_sides (by rw [h₁]; exact hs) (by rw [h₂]; exact ht),h₁,h₂⟩

end InfinitaryCombinatorics.PCF
