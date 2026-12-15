import InfinitaryCombinatorics.PCF.DecodedLabelLaw

/-!
# A directed system of actual decoded graphs localizes the true terminal value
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
/-- Each cone suffices, even though the screens index arbitrary
subsets of the row array. Width is charged only to the given cut. -/
theorem SiteScheduleWitness.screen_limit
    (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (H₀ : Finset Cardinal.{u} → ℕ)
    (hd : ∀ F, d₀ ≤ H₀ F)
    (hkκ : ℵ₀ ≤ κ) (hi : #(Iio i) ≤ κ) (hpκ : ∀ z, κ < rowArray k z)
    {v : ScreenIndex B τ → Cardinal.{u}}
    (ht : ∀ x : ScreenIndex B τ,
      ScheduledGraphValue k μ B Y₀ i U V (screenHeight B x.labels (H₀ x.labels)) (v x))
    (x₀ : ScreenIndex B τ) : SmallOn v κ x₀.cone τ := by
  letI : Nonempty (ScreenIndex B τ) := ⟨x₀⟩
  have hu := h.emission.join h.source.ultra 0
  let W (x : ScreenIndex B τ) := screenSignal B (U.fubini V) x.labels (H₀ x.labels)
  have hl (γ) (hγ : γ < τ) : ∃ x : ScreenIndex B τ, ∀ y ∈ x.cone, (W y).Small (B γ) := by
    obtain ⟨x,hx⟩ := ScreenIndex.omit (B := B) hγ
    exact ⟨x,fun y hy => (h.menu hY hk hp hw hB y.low (hd _)).outside hu.ultra (hx y hy)⟩
  exact smallOn_of_generator_limit (V := W) (b := v)
    ScreenIndex.cone (fun x => ⟨x,Subset.rfl⟩) ScreenIndex.directed
    hkκ (screenCarrier_size hkκ hi) (rowArray_regular hk) hpκ
    (rowArray_progressive hk hp) hB (fun _ => screenSignal_ultra hu.ultra)
    (fun x => (ht x).initial_signal hk hp h.emission h.source.ultra)
    (fun x => screenCarrier_conull hu (screenHeight B x.labels (H₀ x.labels)))
    (fun x => h.screen_top hY hk hp hB (hd _) x.labels) hl x₀

end InfinitaryCombinatorics.PCF
