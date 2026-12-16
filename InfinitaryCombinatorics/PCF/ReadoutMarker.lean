import InfinitaryCombinatorics.PCF.JointSignals

/-!
# Low-coordinate markers at a true sum reading
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X I J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ τ : Cardinal.{u}} {D : Ideal X} {V : X → Ideal I} {p : J → I → A}
  {R : J → Set X} {b : J → Cardinal.{u}}

theorem JechSystem.marker (h : JechSystem a B)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t)
    {K : Ideal I} (hi : ∀ t, #I < a t) (hK : K.IsProper) {r : I → A}
    (ht : HasTrueCofinality (frame (a ∘ r) K) (length τ))
    (hl : ∀ j, a (r j) < τ) : ∃ i ∈ B τ, a i < τ := by
  have hs := ((h.readout_iff hr hp hi hK r).mp ht).1
  by_contra hn
  exact hK.not_eventually_of_forall_not
    (fun j hj => hn ⟨r j,hj,hl j⟩) hs

theorem readout_sum (hr : ∀ t, (a t).IsRegular) (hi : ∀ t, #I < a t)
    (hD : D.IsUltrafilterDual) (hu : ∀ x, (V x).IsUltrafilterDual) (r : I → A) :
    HasTrueCofinality (frame a (D.fubini fun x => (V x).pushforward r)) (length τ) ↔
      HasTrueCofinality (frame (a ∘ r) (D.fubini V)) (length τ) :=
  readout_tcf_iff r hr hi (hD.fubini V hu) τ

end InfinitaryCombinatorics.PCF
