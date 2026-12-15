import InfinitaryCombinatorics.PCF.RisingTraceWidths

/-!
# Common-order stability or a marked ladder on every cofinal trace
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
/-- Both branches use the same anchored family V and its actual height labels.
In the second branch the marks and the input trace can be specified afresh.
All selected sites share one output trace, chosen before the free laws. -/
theorem ExactPanel.inner_order_alternative (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw T i U)
    (ht : TerminalDefect k μ U τ) (Z : Set ℕ) :
    (∃ Y ⊆ Z, IsCofinal Y ∧ U.Eventually fun j => StableInner k τ Y (V j) (s j)) ∨
    (∀ Y ⊆ Z, IsCofinal Y → ∀ P : ℕ → Set (Point δ), (∀ n, U.Eventually (P n)) →
      ∃ W ⊆ Y, IsCofinal W ∧ ∃ x q, MarkedGrowth k T i τ P x q ∧
        (∀ n, SpectralTrace (s (x n)) (heightFr W) (q n) (q n)) ∧
        ∀ N : ℕ, ∃ d, ∀ m ≥ d, m ∈ W →
          Function.Injective (fun p : Fin N => s (x p.val) ⟨m⟩)) := by
  rcases h.stable_or_low hs hk hp hw hB Z with he|hl
  · exact .inl he
  right
  intro Y hy hc P hP
  obtain ⟨W,hW,hc',x,q,hm,hq⟩ := h.common_lows hs hk hp hw hB hU ht hl hP hy hc
  exact ⟨W,hW,hc',x,q,hm,hq,height_trace_injective
    (hs.regular hk (fun j => (h.law j).ultra)) hm.2.1 hq⟩

end InfinitaryCombinatorics.PCF
