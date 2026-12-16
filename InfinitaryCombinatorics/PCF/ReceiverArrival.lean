import InfinitaryCombinatorics.PCF.ReceiverReentry

/-!
# Exact three-way classification on each cofinal subtrace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- If cofinally many actual rows lie below μ, a countable
cofinality must return at a single omega block or a genuine later
input cut. If not, the third case retains all its late values. -/
def ReceiverArrival (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (t : Point δ)
    (a : ℕ) (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) (Z : Set ℕ) : Prop :=
  ArrivesInBlock k t a c σ Z ∨ (∃ q, ReceiverReentry k t q a c σ Z) ∨
    (μ < σ ∧ ∃ b, ∀ n ≥ b, n ∈ Z → μ < c (n+1) ∧ c (n+1) ≤ σ)

theorem ReachableHeights.arrival (r : ReachableHeights c σ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j) : ReceiverArrival k μ t a c σ Z := by
  by_cases hl : IsCofinal {n ∈ Z | c (n+1) < μ}
  · have hδ := (cof_ord_of_cardinal_sequence h.strict h.below he).trans
      ((Ordinal.cof_toType _).trans hd.cof_ord)
    obtain ⟨χ,hχ,hχ',hh⟩ := r.accumulates p h (h.uncountable.trans_eq hδ.symm) hl
    by_cases hc : ∀ ξ < χ, omegaStep ξ < χ
    · exact Or.inr (Or.inl (hh.reentry p h he hχ hχ' hc))
    exact Or.inl (hh.blocks p h hχ' hc)
  have hb : ∃ b, ∀ n ≥ b, n ∈ Z → μ < c (n+1) := by
    by_contra! hn
    apply hl
    intro b
    obtain ⟨n,hl',hn',hle⟩ := hn b
    exact ⟨n,⟨hn',hle.lt_of_ne fun heq =>
      h.singular.not_isRegular (heq ▸ p.late_regular h ⟨n⟩)⟩,hl'⟩
  obtain ⟨b,hb'⟩ := hb
  obtain ⟨n,hn,hn'⟩ := r.cofinal b
  exact Or.inr (Or.inr ⟨(hb' n hn' hn).trans_le (r.cap _ hn),b,
    fun m hm hm' => ⟨hb' m hm hm',r.cap _ hm'⟩⟩)

end InfinitaryCombinatorics.PCF
