import InfinitaryCombinatorics.PCF.GraphHitTransport

/-!
# A late graph on a floor has its true value below the same terminal bound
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
theorem TracePlateau.graph_le (h : TracePlateau k μ B E d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hc : CutLaw E i W)
    (ht : TerminalDefect k μ W τ) {g : Point δ → ℕ} (hg : ∀ t, d ≤ g t)
    (hv : HasTrueCofinality (frame (pairedRow k g) W) (length ν)) :
    ν ≤ τ := by
  have he := terminal_generator_large hk hp hB hc.ultra ht.value
  exact pairedRow_le_of_generator hk hp hB hc.ultra hv
    (W.eventually_mono (W.eventually_and hc.sites he) fun t h' =>
      hB.transitive _ (t,0) h'.2 (h.tail t h'.1.1 _ (hg t)))

theorem DecodedHeight.preserve {g : Point δ → ℕ} (h : DecodedHeight μ B Y₀ i U V g)
    (hs : SaturatedEmission μ B Y₀ i U V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (hh : ∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) (M : Point δ → ℕ)
    (hl : ν < μ)
    (hv : HasTrueCofinality (frame (pairedRow k (e ∘ g)) (U.fubini V)) (length ν)) :
    HasTrueCofinality (frame (pairedRow k (e ∘ g)) (U.fubini (scheduledReturn V J M)))
      (length ν) := by
  have h0 := (hs.join hu 0).ultra
  have h1 := ((hs.schedule hh M).join hu 0).ultra
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed (a := pairedRow k (e ∘ g))
    (fun t => rowArray_regular hk (t,e (g t)+1)) h1
  have hle := pairedRow_le_of_generator hk hp hB h1 hρ
    ((h.graph_hits hs hh M e hl).mpr (pairedRow_generator hk hp hB h0 hv))
  have hge := pairedRow_le_of_generator hk hp hB h0 hv
    ((h.graph_hits hs hh M e (hle.trans_lt hl)).mp (pairedRow_generator hk hp hB h1 hρ))
  exact le_antisymm hle hge ▸ hρ

end InfinitaryCombinatorics.PCF
