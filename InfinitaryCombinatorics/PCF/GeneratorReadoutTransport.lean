import InfinitaryCombinatorics.PCF.GeneratorReadoutTest

/-!
# Transport of genuine cofinality by a single generator system
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
/-- It is enough to transport each generator separately modulo the
same proper ideal. No completeness or regularity of the law is used. -/
theorem JechSystem.readout_transport {A J : Type u} {a : A → Cardinal.{u}}
    {B : Cardinal.{u} → Set A} (h : JechSystem a B)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t)
    (hi : ∀ t, #I < a t) (hj : ∀ t, #J < a t)
    (hK : K.IsProper) (e : I → J) (r : I → A) (q : J → A)
    (he : ∀ ν, K.Eventually fun l => (r l ∈ B ν ↔ q (e l) ∈ B ν)) :
    HasTrueCofinality (frame (a ∘ r) K) (length τ) ↔
      HasTrueCofinality (frame (a ∘ q) (K.pushforward e)) (length τ) := by
  rw [h.readout_iff hr hp hi hK r,h.readout_iff hr hp hj (hK.pushforward e) q]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨K.eventually_mono (K.eventually_and h₁ (he τ)) fun _ hh => hh.2.mp hh.1,
      fun ν hv => K.eventually_mono (K.eventually_and (h₂ ν hv) (he ν))
        fun _ hh hm => hh.1 (hh.2.mpr hm)⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨K.eventually_mono (K.eventually_and
    ((K.pushforward_eventually_iff e _).mp h₁) (he τ)) fun _ hh => hh.2.mpr hh.1,
    fun ν hv => K.eventually_mono (K.eventually_and
      ((K.pushforward_eventually_iff e _).mp (h₂ ν hv)) (he ν))
      fun _ hh hm => hh.1 (hh.2.mp hm)⟩

end InfinitaryCombinatorics.PCF
