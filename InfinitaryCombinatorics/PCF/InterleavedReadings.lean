import InfinitaryCombinatorics.PCF.InterleavedSites

/-!
# The interleaved original addresses themselves have the same true Fréchet reading
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}
  {L : ℕ → Point δ → Cardinal.{u}} {g : ℕ → Point δ → Point δ}
  {T : Set (Point δ)} {e f : ℕ → Point δ}
  {n a R : ℕ} {c b z : ℕ → Cardinal.{u}} {t : Point δ}

theorem RelayProducts.interleaved (p : RelayProducts k V L e f z)
    (w : OrderedGap k μ G C E d y q V)
    (hL : GapReadings k μ G E y V L)
    (hg : RelayAddresses k μ G E y L g) (he : ∀ m, e m ∈ E)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hz : z (n+1) < μ) :
    HasTrueCofinality (frame (horizontalRow k (n+1))
      ((Ideal.finiteSet ℕ).pushforward (g n ∘ f))) (length (z (n+1))) := by
  let J := (Ideal.finiteSet ℕ).pushforward f
  have hj := Ideal.finiteSet_isProper.pushforward f
  have hu (j) := (hL.size (n+1) j).1
  have hr (j) : (horizontalRow k (n+1) j).IsRegular := rowArray_regular ha (j,n+1)
  have ht := true_length_regular hu hj (p.inner (n+1))
  have heq : J.Eventually (fun j => L (n+1) j = horizontalRow k (n+1) (g n j)) :=
    J.eventually_mono (p.chain w hL hg he ha hp hG hz) fun _ h => h.1.symm
  have h := tcf_of_eventual_eq hu (fun j => hr (g n j)) hj ht heq (p.inner (n+1))
  exact tcf_pushforward_of_small_fibres (g n) (fun _ => rfl) hr
    (fun j => (mk_set_le _).trans_lt ((hp j).trans (base_lt_horizontalRow k (n+1) j)))
    hj ht h

end InfinitaryCombinatorics.PCF
