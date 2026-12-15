import InfinitaryCombinatorics.PCF.ScheduledSum

/-!
# A single small screen family with one invariant outer ultrafilter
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
/-- A *small* family of genuine graphs. Each member refines the
prescribed screen in the sense of covering its entire generator
union. The lower starting row may depend on the member's own screen.
The family, component values and outer law precede the schedules. -/
structure ReturnedHeightFamily (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ)) (i : Point δ)
    (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ)) (τ : Cardinal.{u})
    (F₀ : Finset Cardinal.{u}) (H₀ : Finset Cardinal.{u} → ℕ)
    (G₀ : X₀ → Finset Cardinal.{u}) (t₀ : X₀ → Cardinal.{u}) (L₀ : Ideal X₀) : Prop where
  size : #X₀ ≤ max ℵ₀ #(Iio i)
  low : ∀ x, ∀ γ ∈ G₀ x, γ < τ
  refines : ∀ x, screenUnion B F₀ ⊆ screenUnion B (G₀ x)
  avoids : ∀ x, t₀ x ≤ τ ∧ t₀ x ∉ F₀
  value : ∀ x, ScheduledGraphValue k μ B Y₀ i U V
    (screenHeight B (G₀ x) (H₀ (G₀ x))) (t₀ x)
  ultra : L₀.IsUltrafilterDual
  outer : HasTrueCofinality (frame t₀ L₀) (length τ)
  initial : HasTrueCofinality (frame (rowArray k)
    (L₀.fubini fun x => screenSignal B (U.fubini V) (G₀ x) (H₀ (G₀ x)))) (length τ)
  returned : ∀ J : X₀ → Point δ → ℕ → Point δ → Ideal (Point δ),
    (∀ x j m, UniversalAnchorKernel μ B Y₀ i (J x j m)) → ∀ M : X₀ → Point δ → ℕ,
      HasTrueCofinality (frame (rowArray k)
        (scheduledScreenSum B U V G₀ (H₀ ∘ G₀) L₀ J M)) (length τ)

theorem ReturnedHeightFamily.size_lt
    (h : ReturnedHeightFamily k μ B Y₀ i U V τ F₀ H₀ G₀ t₀ L₀)
    (hu : ℵ₀ < δ) : #X₀ < δ := by
  have ho : #(Iio i) < δ := (mk_Iio_lt i (by simp)).trans_eq (mk_ord_toType δ)
  exact h.size.trans_lt (max_lt hu ho)

end InfinitaryCombinatorics.PCF
