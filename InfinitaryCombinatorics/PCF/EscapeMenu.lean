import InfinitaryCombinatorics.PCF.ScreenGraphOrbit

/-!
# One graph avoiding a complete prescribed finite family of low generators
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
/-- The finite screen is arbitrary, but the same emission and the same
stationary cut work for all such screens. -/
structure ScreenGraphMenu (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ))
    (τ : Cardinal.{u}) (F₀ : Finset Cardinal.{u}) (d : ℕ) : Prop where
  decoded : DecodedHeight μ B Y₀ i U V (screenHeight B F₀ d)
  clear : (U.fubini V).Eventually (fun t => clearsScreen B F₀ d (screenHeight B F₀ d t) t)
  avoid : ∃ ν ≤ τ, ν ∉ F₀ ∧ ScheduledGraphValue k μ B Y₀ i U V (screenHeight B F₀ d) ν
  recode : ∀ e : ℕ → ℕ, (∀ n ≥ d, d ≤ e n) →
    ∃ ν ≤ τ, ScheduledGraphValue k μ B Y₀ i U V (e ∘ screenHeight B F₀ d) ν

theorem SiteScheduleWitness.menu (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hf : ∀ γ ∈ F₀, γ < τ) (hd : d₀ ≤ d) :
    ScreenGraphMenu k μ B Y₀ i U V τ F₀ d := by
  obtain ⟨hx,hc⟩ := h.decode hk hp hw hB hf d
  have hr (e : ℕ → ℕ) (he : ∀ n ≥ d, d ≤ e n) :=
    h.graph_orbit (e := e) hY hk hp hB hx
      (fun t => hd.trans (he _ (floor_le_screenHeight t)))
  refine ⟨hx,hc,?_,hr⟩
  obtain ⟨ν,hl,hv⟩ := hr id (fun _ hn => hn)
  refine ⟨ν,hl,?_,hv⟩
  intro hn
  exact pairedRow_ne_of_avoid hk hp hB (h.emission.join h.source.ultra 0).ultra
    (h := screenHeight B F₀ d) hv.initial
    ((U.fubini V).eventually_mono hc fun _ ht => ht.2 _ hn) rfl

end InfinitaryCombinatorics.PCF
