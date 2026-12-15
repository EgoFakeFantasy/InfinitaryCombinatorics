import InfinitaryCombinatorics.PCF.SimultaneousScreenLaw

/-!
# One compressed law avoids all relevant low generators simultaneously
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
  {X₀ : Type u} {A₀ : Set (Point δ × ℕ)} {t₀ : X₀ → Cardinal.{u}}
  {G₀ : X₀ → Finset Cardinal.{u}} {L₀ : Ideal X₀}
  {d₁ : X₀ → ℕ} {H₀ : Finset Cardinal.{u} → ℕ}
  {Λ : Type u} {H₁ : Λ → Finset Cardinal.{u} → ℕ} {w : Λ → X₀ → Cardinal.{u}}
  {p : Λ → Finset Cardinal.{u} → Finset Cardinal.{u}}
theorem SiteScheduleWitness.joint_cone
    (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B)
    (hkκ : ℵ₀ ≤ κ) (hi : #(Iio i) ≤ κ) (hpκ : ∀ z, κ < rowArray k z)
    (hj : #Λ ≤ κ) (hP : ∀ r, ScreenProgram B τ d₀ (p r) (H₁ r))
    (x₀ : ScreenIndex B τ) :
    ∃ (X : Type u) (s : X → ScreenIndex B τ) (L : Ideal X),
      #X ≤ κ ∧ L.IsUltrafilterDual ∧ (∀ x, s x ∈ x₀.cone) ∧
      ∀ r, HasTrueCofinality (frame (rowArray k)
        (L.fubini fun x => programSignal B τ (U.fubini V) (p r) (H₁ r) (s x))) (length τ) := by
  letI : Nonempty (ScreenIndex B τ) := ⟨x₀⟩
  have hu := h.emission.join h.source.ultra 0
  let W (r) := programSignal B τ (U.fubini V) (p r) (H₁ r)
  have hl (r γ) (hγ : γ < τ) : ∃ x : ScreenIndex B τ, ∀ y ∈ x.cone, (W r y).Small (B γ) := by
    obtain ⟨x,hx⟩ := ScreenIndex.omit (B := B) hγ
    refine ⟨x,fun y hy => ?_⟩
    have hm := h.menu hY hk hp hw hB ((hP r).low _ y.low) ((hP r).threshold _ y.low)
    exact hm.outside hu.ultra ((hx y hy).trans ((hP r).cover _ y.low))
  exact sized_joint_localization (V := W) (S := ScreenIndex.cone)
    (T := fun _ => screenCarrier i) (τ := fun _ => τ)
    (fun x => ⟨x,Subset.rfl⟩) ScreenIndex.directed hkκ hj
    (fun _ => screenCarrier_size hkκ hi) (rowArray_regular hk) hpκ
    (rowArray_progressive hk hp) hB (fun _ _ => screenSignal_ultra hu.ultra)
    (fun r x => screenCarrier_conull hu (screenHeight B (p r x.labels) (H₁ r (p r x.labels))))
    (fun r x => h.screen_top hY hk hp hB ((hP r).threshold _ x.low) _) hl x₀

end InfinitaryCombinatorics.PCF
