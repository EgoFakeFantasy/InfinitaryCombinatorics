import InfinitaryCombinatorics.PCF.ReadoutMarker

/-!
# One small sum for every requested product and every marked event
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X I J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ τ : Cardinal.{u}} {D : Ideal X} {V : X → Ideal I} {p : J → I → A}
  {R : J → Set X} {b : J → Cardinal.{u}}

theorem joint_law_sample (hk : ℵ₀ ≤ κ) (hj : #J ≤ κ) (ha : #A ≤ κ)
    (hi : #I ≤ κ) (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, κ < a t)
    (hB : JechSystem a B) (hD : D.IsUltrafilterDual)
    (hu : ∀ x, (V x).IsUltrafilterDual) (hR : ∀ j, D.Eventually (R j))
    (ht : ∀ j, HasTrueCofinality (frame (a ∘ p j) (D.fubini V)) (length (b j)))
    (hl : ∀ j i, a (p j i) < b j) :
    ∃ (Y : Type u) (e : Y → X) (U : Ideal Y),
      #Y ≤ κ ∧ U.IsUltrafilterDual ∧
      ∀ j, U.Eventually (fun y => e y ∈ R j) ∧
        HasTrueCofinality (frame (a ∘ p j) (U.fubini fun y => V (e y))) (length (b j)) := by
  let F (j : J) (x : X) := (V x).pushforward (p j)
  have hv (t) := hi.trans_lt (hp t)
  have hm (j) := hB.marker hr (fun t => ha.trans_lt (hp t)) hv (hD.fubini V hu).1 (ht j) (hl j)
  obtain ⟨Y,e,U,hY,hU,hs⟩ := joint_signal_lift (F := F) hk hj ha hr hp hB hD
    (fun j x => (hu x).pushforward _) hm hR
    (fun j => (readout_sum hr hv hD hu (p j)).mpr (ht j))
  exact ⟨Y,e,U,hY,hU,fun j => ⟨(hs j).1,
    (readout_sum (V := fun y => V (e y)) hr hv hU (fun y => hu (e y)) (p j)).mp (hs j).2⟩⟩

end InfinitaryCombinatorics.PCF
