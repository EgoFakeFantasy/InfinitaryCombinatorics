import InfinitaryCombinatorics.PCF.JointChoiceScreen

/-!
# Stationarily many cuts with common outer laws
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
theorem PersistentFloor.joint_screens (h : PersistentFloor k μ B R d₀)
    (hr : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ Y₀, FloorPanelStack k μ B R d₀ Y₀ ∧ PcfProject.Stationary {i ∈ R |
      ∃ U τ V, SiteScheduleWitness k μ B Y₀ i τ U V ∧
        ∀ F : Finset Cardinal.{u}, (∀ γ ∈ F, γ < τ) →
        ∀ Λ : Type u, #Λ ≤ max ℵ₀ #(Iio i) →
        ∀ p : Λ → Finset Cardinal.{u} → Finset Cardinal.{u},
        ∀ H : Λ → Finset Cardinal.{u} → ℕ, (∀ z, ScreenProgram B τ d₀ (p z) (H z)) →
        ∃ (X : Type u) (G : X → Finset Cardinal.{u}) (v : Λ → X → Cardinal.{u}) (L : Ideal X),
          JointScreenFamily k μ B Y₀ i U V τ F p H G v L} := by
  obtain ⟨Y,hY,hs⟩ := h.schedules hr hd hu hk hg hc hw hRE hED hR hdm
  refine ⟨Y,hY,stationary_mono ?_ hs⟩
  rintro i ⟨hi,U,τ,V,hv⟩
  exact ⟨hi,U,τ,V,hv,fun _ hf _ hj _ _ hm => hv.common_screens (hY.plateau 0) hu
    (fun j => (hu.trans (hk j)).le) (fun j => (mk_ord_toType δ).trans_lt (hk j))
    hw hr.system hf hj hm⟩

end InfinitaryCombinatorics.PCF
