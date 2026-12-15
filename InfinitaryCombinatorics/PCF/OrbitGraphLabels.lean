import InfinitaryCombinatorics.PCF.CofinalGraphMenu

/-!
# Actual labels read by the canonical first-exit graphs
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
/-- Only the canonical finite-screen decoders are used. A label of
an arbitrary graph is not included merely because it is attainable. -/
def orbitGraphLabels (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ))
    (τ : Cardinal.{u}) (d : ℕ) : Set Cardinal.{u} :=
  {ν | ν ≤ τ ∧ ∃ F : Finset Cardinal.{u}, (∀ γ ∈ F, γ < τ) ∧
    ScheduledGraphValue k μ B Y₀ i U V (screenHeight B F d) ν}

theorem SiteScheduleWitness.screen_top (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hd : d₀ ≤ d)
    (F : Finset Cardinal.{u}) :
    (U.fubini V).Eventually fun t => (t,screenHeight B F d t+1) ∈ B τ := by
  obtain ⟨Z,hz⟩ := h.kernel
  have ht : TerminalDefect k μ (U.fubini V) τ :=
    h.returned (fun _ _ => Z) (fun _ _ => hz) (fun _ => 0)
  have hc := h.emission.join h.source.ultra 0
  have he := terminal_generator_large hk hp hB hc.ultra ht.value
  exact (U.fubini V).eventually_mono ((U.fubini V).eventually_and hc.sites he)
    fun t ht' => hB.transitive _ (t,0) ht'.2
      (hY.tail t ht'.1.1 _ (hd.trans (floor_le_screenHeight t)))

end InfinitaryCombinatorics.PCF
