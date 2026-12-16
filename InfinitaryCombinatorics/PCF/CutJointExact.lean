import InfinitaryCombinatorics.PCF.CutJointGate

/-!
# Exact lift of both full marginals, on the same space of actual laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
theorem ClubPressure.joint_iff (w : ClubPressure E P) (hv : V.IsProper) :
    (∃ K : Ideal (CutFiber P), K.IsProper ∧ K.pushforward CutFiber.site = J ∧
      K.fubini CutFiber.law = V) ↔ MarginalGate (clubSites P) J V := by
  refine ⟨fun ⟨_,_,h₁,h₂⟩ => MarginalGate.necessary w h₁ h₂,fun g => ?_⟩
  have hr (x : CutFiber P) := (x.cut w).ultra
  exact ⟨_,sumDemand.proper_left hr hv (g.source w),g.site,sumDemand.exact hr (g.source w)⟩

theorem MarginalGate.ultra_gate (P : Point δ → Set (Ideal (Point δ))) (hv : V.IsUltrafilterDual)
    (hj : J.IsProper) (h : ∀ T : Set (Point δ), V.Eventually T → J.Eventually (clubSites P T)) :
    MarginalGate (clubSites P) J V := by
  refine ⟨?_,h⟩
  intro T ht
  apply (hv.small_or_compl_small T).resolve_right
  intro hh
  exact hj.not_eventually_of_forall_not (fun _ hx => hx.2 hx.1)
    (J.eventually_and (h T hh) (show J.Eventually (fun i => i ∉ clubSites P T) from
      J.subset_small ht fun _ hx => not_not.mp hx))

theorem ClubPressure.joint_ultra_iff (w : ClubPressure E P)
    (hj : J.IsUltrafilterDual) (hv : V.IsUltrafilterDual) :
    (∃ K : Ideal (CutFiber P), K.IsUltrafilterDual ∧ K.pushforward CutFiber.site = J ∧
      K.fubini CutFiber.law = V) ↔
        ∀ T : Set (Point δ), V.Eventually T → J.Eventually (clubSites P T) := by
  refine ⟨fun ⟨_,_,h₁,h₂⟩ => (MarginalGate.necessary w h₁ h₂).carries,fun h => ?_⟩
  have hr (x : CutFiber P) := (x.cut w).ultra
  obtain ⟨Q,hQ,hq,hs⟩ := sumDemand.lift hr hv ((MarginalGate.ultra_gate P hv hj.1 h).source w)
  have hl := Ideal.le_trans (siteCylinder.above P J) (Ideal.pushforward_mono hq CutFiber.site)
  refine ⟨Q,hQ,Ideal.ext (fun T => ⟨?_,hl T⟩),hs⟩
  exact fun ht => (hj.small_or_compl_small T).resolve_right fun hn =>
    (hQ.pushforward CutFiber.site).not_small_and_compl_small T ⟨ht,hl _ hn⟩

end InfinitaryCombinatorics.PCF
