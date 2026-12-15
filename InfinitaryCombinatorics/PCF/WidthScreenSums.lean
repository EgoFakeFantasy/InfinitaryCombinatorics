import InfinitaryCombinatorics.PCF.JointScreenFamily

/-!
# Simultaneously schedule a cut-width family of screen refinements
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
theorem SiteScheduleWitness.common_screens
    (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hu : ℵ₀ < δ) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hf : ∀ γ ∈ F₀, γ < τ)
    (hj : #Λ ≤ max ℵ₀ #(Iio i)) (hP : ∀ r, ScreenProgram B τ d₀ (p r) (H₁ r)) :
    ∃ (X : Type u) (G : X → Finset Cardinal.{u}) (v : Λ → X → Cardinal.{u}) (L : Ideal X),
      JointScreenFamily k μ B Y₀ i U V τ F₀ p H₁ G v L := by
  let κ := max ℵ₀ #(Iio i)
  have hκ : κ < δ := max_lt hu ((mk_Iio_lt i (by simp)).trans_eq (mk_ord_toType δ))
  have hpκ (z) : κ < rowArray k z := by
    have hl : #(Point δ) ≤ #(Point δ × ℕ) :=
      mk_le_of_injective (f := fun t => (t,0)) fun _ _ h => congrArg Prod.fst h
    exact (hκ.trans_eq (mk_ord_toType δ).symm).trans_le hl |>.trans (rowArray_progressive hk hp z)
  let x₀ : ScreenIndex B τ := ScreenIndex.ofLabels hf
  obtain ⟨X,s,L,hX,hL,hs,ht⟩ := h.joint_cone hY hk hp hw hB (le_max_left _ _)
    (le_max_right _ _) hpκ hj hP x₀
  let G (x) := (s x).labels
  have hl (x) : ∀ γ ∈ G x, γ < τ := (s x).low
  have hr (x) : screenUnion B F₀ ⊆ screenUnion B (G x) := by
    dsimp [G]
    rw [← (s x).same]
    exact hs x
  choose v hv using fun r => h.screen_reading (G₀ := p r ∘ G) (H₀ := H₁ r)
    hY hk hp hw hB hX (fun z => hX.trans_lt (hpκ z)) hL
    (fun x => (hP r).low _ (hl x)) (fun x => (hr x).trans ((hP r).cover _ (hl x)))
    (fun x => (hP r).threshold _ (hl x)) (ht r)
  exact ⟨X,G,v,L,hX,hl,hr,hL,hv⟩

end InfinitaryCombinatorics.PCF
