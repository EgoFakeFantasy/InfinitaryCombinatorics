import InfinitaryCombinatorics.PCF.TerminalSquareCertificate

/-!
# Realize every low missing reading exactly, or witness a strict square jump
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

theorem SquareTall.certificate (hs : SquareTall k X i) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) :
    ∃ ν, omegaSquareStep (k i) < ν ∧ TerminalSquareCertificate k X i ν := by
  obtain ⟨τ,hτ,U,hU,ht⟩ := hs
  have hle : omegaStep (k i) ≤ omegaSquareStep (k i) :=
    le_ciSup (f := fun n : ℕ => omegaStep^[n] (k i)) Cardinal.bddAbove_of_small 1
  have hg := hU.gap_of_above h ht
    ((Order.succ_le_of_lt (lt_omegaStep _)).trans_lt (hle.trans_lt hτ))
  obtain ⟨ν,_,he,hcert⟩ := hU.square_terminal h hi ht hg
  exact ⟨ν,he.elim (fun e => hτ.trans_eq e.symm) id,hcert⟩

theorem CutLaw.exact_defect (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) (ht : TerminalDefect k μ U τ)
    (hle : τ ≤ omegaSquareStep (k i)) : TerminalSquareCertificate k X i τ := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ X) hU.strict_limit)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large i)
  have hg (j) (hj : j < i) := hU.terminal_gap h.uncountable h.large h.strict hs ht hj
  obtain ⟨ν,hν,he,hcert⟩ := hU.square_terminal h hi ht.value hg
  exact (he.resolve_right fun hx => hx.not_ge (hν.trans hle)) ▸ hcert

end InfinitaryCombinatorics.PCF
