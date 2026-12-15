import InfinitaryCombinatorics.PCF.RisingHeights
import InfinitaryCombinatorics.PCF.GeneratorLaw

/-!
# Height cones and small captures on every cofinal subsequence

The site law is fixed. The smallness hypothesis is on the support
inside the original progressive product, never on the number of
graphs or on the cofinality of the reduced height order.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ θ τ : Cardinal.{u}} {U : Ideal I} {P : (I → ℕ) → Prop}
  {r : I → ℕ → A} {T : Set A}

def HeightCone (U : Ideal I) (P Q : (I → ℕ) → Prop) : Prop :=
  ∃ d : I → ℕ, ∀ g, P g → (U.Eventually fun i => d i < g i) → Q g

/-- Evaluate a graph without changing the law on the sites. -/
def heightLaw (U : Ideal I) (r : I → ℕ → A) (g : I → ℕ) : Ideal A :=
  U.pushforward fun i => r i (g i)

/-- An increasing sequence of strict lower labels, read over the same
U. Every cofinal subsequence individually captures τ on a small set. -/
structure RisingSpectrum (a : A → Cardinal.{u}) (r : I → ℕ → A)
    (U : Ideal I) (P : (I → ℕ) → Prop) (κ θ τ : Cardinal.{u})
    (f : Point θ → I → ℕ) (b : Point θ → Cardinal.{u}) : Prop where
  order : HeightChain U θ f
  allowed : ∀ x, P (f x)
  strict : StrictMono b
  lower : ∀ x, b x < τ
  regular : ∀ x, (b x).IsRegular
  wide : ∀ x, κ < b x
  graph : ∀ x, HasTrueCofinality (frame a (heightLaw U r (f x))) (length (b x))
  captures : ∀ S, IsCofinal S → SmallOn b κ S τ

theorem HeightChain.captures {f : Point θ → I → ℕ} {b : Point θ → Cardinal.{u}}
    (hf : HeightChain U θ f) (hθ : θ.IsRegular)
    (hu : U.IsUltrafilterDual) (hk : ℵ₀ ≤ κ) (hT : #T ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i) (ha : ∀ i, #A < a i)
    (hB : JechSystem a B) (had : ∀ x, P (f x))
    (hbig : ∀ x, (heightLaw U r (f x)).Eventually (T ∩ B τ : Set A))
    (hlo : ∀ ν < τ, HeightCone U P (fun g => (heightLaw U r g).Small (B ν)))
    (hgraph : ∀ x, HasTrueCofinality (frame a (heightLaw U r (f x))) (length (b x)))
    (S : Set (Point θ)) (hc : IsCofinal S) : SmallOn b κ S τ := by
  letI := point_nonempty hθ
  let V (x) := heightLaw U r (f x)
  let W (x : Point θ) := S ∩ Ici x
  have hw (x) : (W x).Nonempty := by
    obtain ⟨y,hy,h⟩ := hc x
    exact ⟨y,hy,h⟩
  have hd (x y) : ∃ z, W z ⊆ W x ∩ W y :=
    ⟨max x y,fun _ h => ⟨⟨h.1,(le_max_left x y).trans h.2⟩,
      h.1,(le_max_right x y).trans h.2⟩⟩
  have hl (ν) (hν : ν < τ) : ∃ x, ∀ y ∈ W x, (V y).Small (B ν) := by
    obtain ⟨d,h⟩ := hlo ν hν
    obtain ⟨x,hx⟩ := hf.reaches d
    refine ⟨x,fun y hy => h _ (had y) ?_⟩
    rcases (show x ≤ y from hy.2).eq_or_lt with rfl | hxy
    · exact hx
    exact U.eventually_mono (U.eventually_and hx (hf.strict hxy)) fun _ p => p.1.trans p.2
  obtain ⟨x⟩ := point_nonempty hθ
  exact (smallOn_of_generator_limit W hw hd hk hT hr hp ha hB
    (V := V) (fun _ => hu.pushforward _) hgraph
    (fun x => (V x).eventually_mono (hbig x) fun _ h => h.1)
    (fun x => (V x).eventually_mono (hbig x) fun _ h => h.2) hl x).mono inter_subset_left

end InfinitaryCombinatorics.PCF
