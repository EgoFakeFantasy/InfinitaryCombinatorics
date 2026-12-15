import InfinitaryCombinatorics.PCF.JointScreenCone

/-!
# Reading and rescheduling a fixed compressed cone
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
theorem SiteScheduleWitness.screen_reading
    (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B)
    (hs : #X₀ ≤ max ℵ₀ #(Iio i)) (hpX : ∀ z, #X₀ < rowArray k z)
    (hL : L₀.IsUltrafilterDual)
    (hl : ∀ x, ∀ γ ∈ G₀ x, γ < τ)
    (hr : ∀ x, screenUnion B F₀ ⊆ screenUnion B (G₀ x))
    (hd : ∀ x, d₀ ≤ H₀ (G₀ x))
    (ht : HasTrueCofinality (frame (rowArray k)
      (L₀.fubini fun x => screenSignal B (U.fubini V) (G₀ x) (H₀ (G₀ x)))) (length τ)) :
    ∃ v : X₀ → Cardinal.{u}, ReturnedHeightFamily k μ B Y₀ i U V τ F₀ H₀ G₀ v L₀ := by
  choose v hv _ ha using fun x => (h.menu hY hk hp hw hB (hl x) (hd x)).avoid
  have hU := (h.emission.join h.source.ultra 0).ultra
  let W (x) := screenSignal B (U.fubini V) (G₀ x) (H₀ (G₀ x))
  have hW (x) : (W x).IsUltrafilterDual := screenSignal_ultra hU
  have ho := labels_of_fubini_value (rowArray_regular hk) hpX hW
    (fun x => (ha x).initial_signal hk hp h.emission h.source.ultra) hL ht
  refine ⟨v,hs,hl,hr,?_,ha,hL,ho,ht,?_⟩
  · intro x
    refine ⟨hv x,?_⟩
    intro hn
    have hg := pairedRow_generator hk hp hB hU (ha x).initial
    have hm := (h.menu hY hk hp hw hB (hl x) (hd x)).outside hU
      (γ := v x) (fun _ hh => hr x ⟨_,hn,hh⟩)
    exact (hW x).not_small_and_compl_small _ ⟨hm,hg⟩
  exact ScheduledGraphValue.stable_sum (G₀ := G₀)
    (d₁ := H₀ ∘ G₀) ha hk hp h.emission h.source.ultra hpX hL ho

/-- The support, membership in the starting cone, and the outer law
are chosen *before* the program parameter, not for each parameter. -/
structure JointScreenFamily (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ)) (i : Point δ)
    (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ)) (τ : Cardinal.{u})
    (F₀ : Finset Cardinal.{u})
    (p : Λ → Finset Cardinal.{u} → Finset Cardinal.{u}) (H₁ : Λ → Finset Cardinal.{u} → ℕ)
    (G₀ : X₀ → Finset Cardinal.{u}) (w : Λ → X₀ → Cardinal.{u}) (L₀ : Ideal X₀) : Prop where
  size : #X₀ ≤ max ℵ₀ #(Iio i)
  low : ∀ x, ∀ γ ∈ G₀ x, γ < τ
  refines : ∀ x, screenUnion B F₀ ⊆ screenUnion B (G₀ x)
  ultra : L₀.IsUltrafilterDual
  run : ∀ r, ReturnedHeightFamily k μ B Y₀ i U V τ F₀ (H₁ r) (p r ∘ G₀) (w r) L₀

end InfinitaryCombinatorics.PCF
