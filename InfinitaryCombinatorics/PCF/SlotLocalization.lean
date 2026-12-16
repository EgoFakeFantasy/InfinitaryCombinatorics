import InfinitaryCombinatorics.PCF.JointThresholds

/-!
# The exceptional region can be discarded station by station, uniformly over slots
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X : Type u} {J L K U : Ideal X}
  {a b : X → Cardinal.{u}} {τ μ : Cardinal.{u}}

theorem cylinder_guard_small {Y : X × ℕ → Prop} {Q : Ideal (X × ℕ)} :
    (guardedIdeal (stationCylinder J) Q).Small Y ↔
      ∃ E : Set X, J.Small E ∧ Q.Small fun p => Y p ∧ p.1 ∉ E := by
  constructor
  · rintro ⟨Z,hZ,hY⟩
    refine ⟨{l | ∃ r, Z (l,r)},hZ,Q.subset_small hY ?_⟩
    exact fun p hp => ⟨hp.1,fun hz => hp.2 ⟨p.2,hz⟩⟩
  rintro ⟨E,hE,hY⟩
  exact ⟨fun p => p.1 ∈ E,J.subset_small hE fun _ h => h.choose_spec,hY⟩

theorem Generates.guarded {S : Set X} (h : Generates a τ S) (J : Ideal X) (T : Set X) :
    (guardedIdeal J (belowIdeal a (Order.succ τ))).Small T ↔
    (guardedIdeal J (belowIdeal a τ)).Small (T \ S : Set X) := by
  constructor
  · rintro ⟨Z,hZ,hT⟩
    refine ⟨Z,hZ,(belowIdeal a τ).subset_small ((h {x | x ∈ T ∧ ¬ Z x}).mp hT) ?_⟩
    exact fun _ hx => ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩
  rintro ⟨Z,hZ,hT⟩
  refine ⟨Z,hZ,(h {x | x ∈ T ∧ ¬ Z x}).mpr ?_⟩
  exact (belowIdeal a τ).subset_small hT fun _ hx => ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩

end InfinitaryCombinatorics.PCF
