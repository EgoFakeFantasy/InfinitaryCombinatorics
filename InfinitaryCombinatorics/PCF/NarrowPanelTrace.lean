import InfinitaryCombinatorics.PCF.CleanPanelOrders

/-!
# Simultaneous true cofinality for the entire band and for all selected anchors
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
theorem ExactPanel.narrow_trace (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (ht : TerminalDefect k μ U τ)
    (hn : ThinPureRows k R i τ) :
    ∃ F Z, PurifiedBand k B R i τ F Z ∧ (bandIdeal k B R i τ F Z).IsProper ∧
      SpectralTrace (rowArray k) (bandIdeal k B R i τ F Z) τ τ ∧
      U.Eventually fun j => CommonCleanTrace k B R i τ F Z (V j) (s j) := by
  obtain ⟨_,_,hz,hz'⟩ := hn.bound_layers B
  obtain ⟨G,Y,_,_,hc⟩ := hz'.purify hg finite_empty (fun _ h' => h'.elim) hz
  have he := h.clean_orders hs hk hp hw hB hu ht hc
  have hq : (bandIdeal k B R i τ G Y).IsProper := by
    by_contra h'
    exact hu.1.not_eventually_of_forall_not
      (P := fun j => CommonCleanTrace k B R i τ G Y (V j) (s j))
      (fun _ hj => h' (hj.1.proper hc.cofinal)) he
  exact ⟨G,Y,hc,hq,hc.trace hk hp hB hq,he⟩

end InfinitaryCombinatorics.PCF
