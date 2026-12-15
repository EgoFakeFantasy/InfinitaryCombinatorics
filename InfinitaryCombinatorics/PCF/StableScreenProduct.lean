import InfinitaryCombinatorics.PCF.ScreenSupportBound

/-!
# Independent schedules on a fixed outer product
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
noncomputable section

/-- Use actual receiving sites, with a schedule varying across graphs
as well as across emitting sites and walk steps. -/
def screenSignal (B : Cardinal.{u} → Set (Point δ × ℕ))
    (W : Ideal (Point δ)) (F : Finset Cardinal.{u}) (d : ℕ) : Ideal (Point δ × ℕ) :=
  heightLaw W (fun t n => (t,n+1)) (screenHeight B F d)

end

theorem ScheduledGraphValue.signal
    (h : ScheduledGraphValue k μ B Y₀ i U V (screenHeight B F₀ d) ν)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hs : SaturatedEmission μ B Y₀ i U V) (hu : U.IsUltrafilterDual)
    (hh : ∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) (M : Point δ → ℕ) :
    HasTrueCofinality (frame (rowArray k)
      (screenSignal B (U.fubini (scheduledReturn V J M)) F₀ d)) (length ν) :=
  (raw_height_iff hk hp ((hs.schedule hh M).join hu 0).ultra _ _).mpr (h.stable J hh M)

theorem screenSignal_ultra (hu : W.IsUltrafilterDual) :
    (screenSignal B W F₀ d).IsUltrafilterDual :=
  hu.pushforward _

end InfinitaryCombinatorics.PCF
