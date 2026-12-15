import InfinitaryCombinatorics.PCF.StableScreenProduct

/-!
# Each screen has a genuine value at the original product law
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
theorem ScheduledGraphValue.initial_signal
    (h : ScheduledGraphValue k μ B Y₀ i U V (screenHeight B F₀ d) ν)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hs : SaturatedEmission μ B Y₀ i U V) (hu : U.IsUltrafilterDual) :
    HasTrueCofinality (frame (rowArray k) (screenSignal B (U.fubini V) F₀ d)) (length ν) :=
  (raw_height_iff hk hp (hs.join hu 0).ultra _ _).mpr h.initial

/-- To avoid a low label, it suffices to cover its generator, not
necessarily to name it in the chosen finite list. -/
theorem ScreenGraphMenu.outside
    (h : ScreenGraphMenu k μ B Y₀ i U V τ F₀ d)
    (hu : (U.fubini V).IsUltrafilterDual)
    (hcov : B γ ⊆ screenUnion B F₀) :
    (screenSignal B (U.fubini V) F₀ d).Small (B γ) := by
  let W := screenSignal B (U.fubini V) F₀ d
  have hw : W.IsUltrafilterDual := screenSignal_ultra hu
  apply (hw.small_iff_not_eventually _).mpr
  intro hh
  change (U.fubini V).Eventually (fun t => (t,screenHeight B F₀ d t+1) ∈ B γ) at hh
  apply hu.1.not_eventually_false
  apply (U.fubini V).eventually_mono ((U.fubini V).eventually_and h.clear hh)
  intro t ht
  obtain ⟨ν,hν,hmem⟩ := hcov ht.2
  exact ht.1.2 ν hν hmem

end InfinitaryCombinatorics.PCF
