import InfinitaryCombinatorics.PCF.MarginPullback

/-!
# Same-law lower transfer over two fixed coordinate selectors
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

/-- The first product is on the literal pushed law. Neither map
is required to be injective. -/
theorem JechSystem.margin_le {I X Z : Type u}
    {a : Z → Cardinal.{u}} {G : Cardinal.{u} → Set Z}
    {U : Ideal I} {f : X → Z} {g : I → Z} {q : I → X}
    (h : JechSystem a G) (hr : ∀ z, (a z).IsRegular)
    (hi : ∀ z, #I < a z) (hx : ∀ z, #X < a z)
    (hu : U.IsUltrafilterDual)
    (hp : U.Eventually fun i => f (q i) ∈ G (a (g i)))
    (hf : HasTrueCofinality (frame (a ∘ f) (U.pushforward q)) (length ν))
    (hg : HasTrueCofinality (frame (a ∘ g) U) (length τ)) : ν ≤ τ := by
  have ht : U.Eventually (g ⁻¹' G τ) :=
    (hu.small_or_compl_small _).resolve_left
      (ultra_generator (fun i => hr (g i)) (fun i => hi _)
        ((h.generates τ).comap g hr (fun _ => hi _)) hu hg)
  apply Order.lt_succ_iff.mp
  apply (cofBelow_iff _ hf _).mp
  apply ((h.generates τ).comap f hr (fun _ => hx _)).small _ (hu.pushforward q)
  intro he
  exact (hu.pushforward q).not_small_and_compl_small _ ⟨he,U.eventually_mono
    (U.eventually_and ht hp) fun i hh => h.transitive _ (g i) hh.1 hh.2⟩

end InfinitaryCombinatorics.PCF
