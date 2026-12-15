import InfinitaryCombinatorics.PCF.JointLabelProduct

/-!
# Independent refinements of one finite low screen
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
/-- A refinement may depend on the entire common finite list. Only
containment of the union on the actual array is required. -/
structure ScreenProgram (B : Cardinal.{u} → Set (Point δ × ℕ)) (τ : Cardinal.{u})
    (d₀ : ℕ) (p : Finset Cardinal.{u} → Finset Cardinal.{u})
    (H : Finset Cardinal.{u} → ℕ) : Prop where
  low : ∀ F, (∀ γ ∈ F, γ < τ) → ∀ γ ∈ p F, γ < τ
  cover : ∀ F, (∀ γ ∈ F, γ < τ) → screenUnion B F ⊆ screenUnion B (p F)
  threshold : ∀ F, (∀ γ ∈ F, γ < τ) → d₀ ≤ H (p F)

theorem ScreenProgram.constant_row (hd : d₀ ≤ d) :
    ScreenProgram B τ d₀ id (fun _ => d) :=
  ⟨fun _ hf => hf,fun _ _ => Subset.rfl,fun _ _ => hd⟩

noncomputable section

/-- The family of raw laws used before any anchor walk. -/
def programSignal (B : Cardinal.{u} → Set (Point δ × ℕ)) (τ : Cardinal.{u})
    (W : Ideal (Point δ)) (p : Finset Cardinal.{u} → Finset Cardinal.{u})
    (H : Finset Cardinal.{u} → ℕ) (x : ScreenIndex B τ) : Ideal (Point δ × ℕ) :=
  screenSignal B W (p x.labels) (H (p x.labels))

end

end InfinitaryCombinatorics.PCF
