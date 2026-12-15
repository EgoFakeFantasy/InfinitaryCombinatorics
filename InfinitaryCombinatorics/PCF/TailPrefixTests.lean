import InfinitaryCombinatorics.PCF.MarkedPrefixCoordinates

/-!
# Active prefix sites and their coherent true-cofinality readings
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
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
/-- Both directions are essential: the generator contains the full
ambient terminal prefix, and a hit of this value implies inclusion
of its whole generator. -/
structure PrefixRelay (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E Q : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop where
  cut : CutLaw Q i U
  below : τ < μ
  value : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)
  cover : ∀ l ∈ E, l < i → (l,0) ∈ G τ
  test : ∀ γ, OnSupport (rowArray k) (G γ) τ → G τ ⊆ G γ

def relaySites (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E Q : Set (Point δ)) : Set (Point δ) :=
  {i | ∃ U τ, PrefixRelay k μ G E Q i U τ}

theorem PrefixRelay.top (h : PrefixRelay k μ G E Q i U τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hs : Q ⊆ E) : PrefixTop k E i τ :=
  (h.cut.enlarge hs).prefix_top hk hp hG h.value h.cover

theorem TestsDefects.relay (h : TestsDefects k μ G R) (hq : Q ⊆ R)
    (hd : DominantTrace k μ G E Q) (hc : CutLaw Q i U) (ht : TerminalDefect k μ U τ) :
    PrefixRelay k μ G E Q i U τ :=
  ⟨hc,ht.below,ht.value,(hd i U τ hc ht).1,h i U τ (hc.enlarge hq) ht⟩

end InfinitaryCombinatorics.PCF
