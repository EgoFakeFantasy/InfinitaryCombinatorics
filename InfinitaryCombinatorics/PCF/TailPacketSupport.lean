import InfinitaryCombinatorics.PCF.TailPacketSites

/-!
# One finite tail family survives every cofinal thinning

These labels come from genuine original-height tail products.
There is no free choice of a different label family for a
thinning or for a lower bound.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
theorem PanelPacket.persistent (h : PanelPacket k B R i U τ G V F y)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : CutLaw R i U) (ht : TerminalDefect k μ U τ)
    (hc : UniformPacketCut k y U Z γ) (hγ : 0 < γ) :
    PersistentPacket k G Z γ τ := by
  refine ⟨hc.1.1,hγ,fun S hs hS ξ hξ => h.support hk hp hw hB hu ht ?_⟩
  apply U.eventually_mono (U.eventually_and (hc.2 ξ hξ) (hc.1.2 S hs hS))
  rintro j ⟨⟨a,ha⟩,hr⟩ m
  obtain ⟨n,⟨hn,hlt⟩,hle⟩ := hr (max a m)
  exact ⟨n,⟨hn,ha n (max_le_iff.mp hle).1 (hs hn),hlt⟩,(max_le_iff.mp hle).2⟩

structure TailReceiver (k : Point δ → Cardinal.{u}) (i : Point δ) (τ : Cardinal.{u})
    (G : ℕ → Set (Point δ)) (l : Point δ) (Z : Set ℕ) : Prop where
  later : i < l
  limit : Order.IsSuccLimit l
  cofinality : Order.cof (Iio l) = ℵ₀
  singular : (k l).IsSingular
  bands : ∀ m : ℕ, omegaStep^[m] (k i) < k l
  bounds : omegaSquareStep (k i) ≤ k l ∧ k l < τ ∧ τ ≤ pseudopower (k l)
  persistent : PersistentPacket k G Z (k l) τ
  dense : ∀ ξ < k l, ∃ a : ℕ, ∀ n ∈ Z, a ≤ n → ∃ j ∈ G n, ξ < k j ∧ j < l

end InfinitaryCombinatorics.PCF
