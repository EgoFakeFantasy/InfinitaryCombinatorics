import InfinitaryCombinatorics.PCF.TerminalFlatten

/-!
# The same outer law reads exactly the same missing value

The upper bound is the true prefix maximum. A smaller inner
label is necessarily named, by uniqueness of this maximum.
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

theorem TerminalPanel.profile (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : TerminalDefect k μ U τ) (hr : R ⊆ E)
    (htop : PrefixTop k E i τ) :
    HasTrueCofinality (frame b U) (length τ) := by
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed (h.regular hk) hu
  have hf := fubini_tcf (a := horizontalRow k 0)
    (fun x => rowArray_regular hk (x,0)) (fun x => (hp x).trans (base_lt_horizontalRow k 0 x))
    V (fun x => (h.law x).ultra) h.value hu hρ
  exact unique_tcf _ hf (h.flatten hk hp hw hB hu ht hr htop) ▸ hρ

theorem TerminalPanel.bound (h : TerminalPanel k μ B R i U V b)
    (hr : R ⊆ E) (htop : PrefixTop k E i τ) (j : Point δ) : b j ≤ τ :=
  htop.2 _ (((h.law j).enlarge hr).on_prefix (h.value j))

theorem TerminalPanel.named (h : TerminalPanel k μ B R i U V b)
    (hd : DominantTrace k μ B E R) (htop : PrefixTop k E i τ)
    (ht : τ < μ) (hj : b j < τ) : b j ∈ range (horizontalRow k 0) := by
  by_contra hn
  have hy : TerminalDefect k μ (V j) (b j) := ⟨hj.trans ht,hn,h.value j⟩
  exact hj.ne ((hd _ _ _ (h.law j) hy).2.1.unique htop)

end InfinitaryCombinatorics.PCF
