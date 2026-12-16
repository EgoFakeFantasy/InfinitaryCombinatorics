import InfinitaryCombinatorics.PCF.SquareAboveLadder

/-!
# A pair of ordinary-width witnesses at a single low defective cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

def SquareCompanion (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (C : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) : Prop :=
  τ < μ ∧ τ ∉ range (horizontalRow k 0) ∧
    TerminalSquareCertificate k C i τ ∧
    ∃ a e c, SquareAboveLadder k C i τ a e c

theorem TerraceReflection.square_companion {D : Set (Point δ)}
    (hr : TerraceReflection k μ G C D) (h : CutRowData k μ G C)
    (hD : D ⊆ C) (hi : Order.cof (Iio i) = ℵ₀) (hd : i ∈ D)
    (hl : ¬ SquareTall k C i) (hU : CutLaw D i U) (ht : TerminalDefect k μ U τ) :
    SquareCompanion k μ C i τ := by
  have hV := hU.enlarge hD
  have hle : τ ≤ omegaSquareStep (k i) :=
    le_of_not_gt fun hx => hl ⟨τ,hx,U,hV,ht.value⟩
  refine ⟨ht.below,ht.missing,hV.exact_defect h hi ht hle,?_⟩
  have hm := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hV.strict_limit)
  have hs := h.continuous.singular h.strict hm h.uncountable (h.large i)
  have hg (j) (hj : j < i) := hV.terminal_gap h.uncountable h.large h.strict hs ht hj
  by_contra hn
  apply hU.ultra.1.not_eventually_of_forall_not _
    (hr.above h.uncountable h.large h.continuous h.strict h.vertical h.system hd hU ht hle)
  rintro j ⟨W,hW,_,hw⟩
  obtain ⟨a,e,c,p,_⟩ := hW.square_above_ladder h hi hg hl hw
  exact hn ⟨a,e,c,p⟩

end InfinitaryCombinatorics.PCF
