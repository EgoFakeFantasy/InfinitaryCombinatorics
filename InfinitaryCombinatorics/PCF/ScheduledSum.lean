import InfinitaryCombinatorics.PCF.GeneratorConeExit

/-!
# The very same outer law works across every coordinatewise schedule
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
noncomputable section

def scheduledScreenSum (B : Cardinal.{u} → Set (Point δ × ℕ))
    (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ))
    (G : X₀ → Finset Cardinal.{u}) (a : X₀ → ℕ) (L : Ideal X₀)
    (J : X₀ → Point δ → ℕ → Point δ → Ideal (Point δ))
    (M : X₀ → Point δ → ℕ) : Ideal (Point δ × ℕ) :=
  L.fubini fun x => screenSignal B (U.fubini (scheduledReturn V (J x) (M x))) (G x) (a x)

end

theorem ScheduledGraphValue.stable_sum
    (ht : ∀ x : X₀, ScheduledGraphValue k μ B Y₀ i U V
      (screenHeight B (G₀ x) (d₁ x)) (t₀ x))
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hs : SaturatedEmission μ B Y₀ i U V) (hu : U.IsUltrafilterDual)
    (hpX : ∀ z, #X₀ < rowArray k z)
    (hL : L₀.IsUltrafilterDual) (ho : HasTrueCofinality (frame t₀ L₀) (length τ))
    (J : X₀ → Point δ → ℕ → Point δ → Ideal (Point δ))
    (hh : ∀ x j m, UniversalAnchorKernel μ B Y₀ i (J x j m))
    (M : X₀ → Point δ → ℕ) :
    HasTrueCofinality (frame (rowArray k)
      (scheduledScreenSum B U V G₀ d₁ L₀ J M)) (length τ) :=
  fubini_tcf (rowArray_regular hk) hpX
    (fun x => screenSignal B (U.fubini (scheduledReturn V (J x) (M x))) (G₀ x) (d₁ x))
    (fun x => screenSignal_ultra (((hs.schedule (hh x) (M x)).join hu 0).ultra))
    (fun x => (ht x).signal hk hp hs hu (hh x) (M x)) hL ho

end InfinitaryCombinatorics.PCF
