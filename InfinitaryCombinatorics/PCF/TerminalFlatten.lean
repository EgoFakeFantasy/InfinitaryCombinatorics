import InfinitaryCombinatorics.PCF.TerminalPanel

/-!
# A reflected Fubini sum cannot lower a capped terminal value

The upper bound uses the *same* wider prefix. For the reverse
bound, membership in a terminal generator reflects back at
almost all sites. Neither law can be replaced independently.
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

theorem TerminalPanel.reflect (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hγ : γ < μ)
    (he : (U.fubini V).Eventually fun t => (t,0) ∈ B γ) :
    U.Eventually fun j => (j,0) ∈ B γ := by
  have ht := (Ideal.fubini_eventually_iff U V _).mp he
  apply U.eventually_mono (U.eventually_and h.anchored ht)
  rintro j ⟨⟨_,_,_,hd,hV,ha⟩,hj⟩
  exact ha.terminal hk hw hB hd hV hγ hj

theorem TerminalPanel.flatten (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : TerminalDefect k μ U τ) (hr : R ⊆ E)
    (htop : PrefixTop k E i τ) :
    HasTrueCofinality (frame (horizontalRow k 0) (U.fubini V)) (length τ) := by
  have hl := h.join hu
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hl.ultra
  have hle := htop.2 _ ((hl.enlarge hr).on_prefix hρ)
  have hge := terminal_le_of_mem hk hp hB hu ht.value
    (h.reflect hk hw hB (hle.trans_lt ht.below)
      (terminal_generator_large hk hp hB hl.ultra hρ))
  exact le_antisymm hle hge ▸ hρ

theorem TerminalPanel.regular (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (j : Point δ) : (b j).IsRegular := by
  obtain ⟨ρ,hρ,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular hk (t,0)) (h.law j).ultra
  exact unique_tcf _ ht (h.value j) ▸ hρ

end InfinitaryCombinatorics.PCF
