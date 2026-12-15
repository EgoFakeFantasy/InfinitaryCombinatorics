import InfinitaryCombinatorics.PCF.AnchorValueBound

/-!
# Every fixed low value is absent on a large set of anchors for all height laws at once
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
theorem ExactPanel.reject_value (h : ExactPanel k μ B R i U τ V b)
    (hs : PureProfile k V s) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : TerminalDefect k μ U τ) (hν : ν < τ) :
    U.Eventually fun j => ∀ Z, ¬ HeightHit (s j) Z ν := by
  have hm := (hu.eventually_or_eventually_not (fun j => (j,0) ∈ B ν)).resolve_left
    (fun he => hν.not_ge (terminal_le_of_mem hk hp hB hu ht.value he))
  apply U.eventually_mono (U.eventually_and hm h.anchored)
  rintro j ⟨hj,_,_,_,_,_,ha⟩ Z ⟨L,hL,hl,hv⟩
  have hfree := freeHeights_of_extends hL hl
  have hV := (h.law j).ultra
  have hU := hfree.left hV
  apply hj
  apply hfree.row hk hw hB (hν.trans ht.below) ha
  exact (hU.small_or_compl_small _).resolve_left
    (ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
      (hB.generates ν) hU (hs.heights hk hp hV hfree hv))

end InfinitaryCombinatorics.PCF
