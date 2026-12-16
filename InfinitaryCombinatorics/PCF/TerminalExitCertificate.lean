import InfinitaryCombinatorics.PCF.TerminalExitFloor

/-!
# All countable common cuts retain an ordinary-width representation on the original trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}
theorem TraceColumn.certificate (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hi : i ∈ StrictLimitPoints E) (hω : Order.cof (Iio i) = ℵ₀) :
    TerminalSquareCertificate k E i (p i) := by
  have gap (j) (hj : j < i) : omegaStep (k j) < k i := by
    obtain ⟨t,ht,hjt,hti⟩ := hi.2 j hj
    exact (omegaStep_le (h.strict hjt) (w.singular t ht)).trans_lt (h.strict hti)
  obtain ⟨ν,_,_,hv⟩ := (z.active i hi).square_terminal h hω (z.reads i) gap
  obtain ⟨U,u,ht⟩ := hv.atTail
  exact (unique_tcf _ ht (z.read w h u)) ▸ hv

theorem TraceColumn.exit_pp (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hi : i ∈ lateFront k E) (he : FirstBlockExit k i j) :
    horizontalRow k 0 j ≤ pseudopower (k i) := by
  obtain ⟨U,a,u,hω,_⟩ := lateFront.mem_iff.mp hi
  exact (z.exit_floor w h hi he).trans (z.certificate w h u.strict_limit hω).2.2.1

end InfinitaryCombinatorics.PCF
