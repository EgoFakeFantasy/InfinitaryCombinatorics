import InfinitaryCombinatorics.PCF.NestedTraceColumn

/-!
# The fixed column computes all cofinal prefix laws, not just one stored witness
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
theorem TraceColumn.read (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C) (u : CutLaw E i U) :
    HasTrueCofinality (frame (horizontalRow k 0) U) (length (p i)) := by
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular h.aleph (j,0)) u.ultra
  have he : τ = p i := (w.maximum h u ht).unique
    (w.maximum h (z.active i u.strict_limit) (z.reads i))
  exact he ▸ ht

theorem TraceColumn.own (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hi : i ∈ E) (hl : i ∈ StrictLimitPoints E) :
    p i = horizontalRow k 0 i :=
  w.nominal h hi (z.active i hl) (z.reads i)

theorem TraceColumn.join (z : TraceColumn k E V₁ p)
    (u : CutLaw (StrictLimitPoints E) i U) : CutLaw E i (U.fubini V₁) := by
  refine ⟨u.ultra.fubini V₁ z.ultra,(Ideal.fubini_eventually_iff _ _ _).mpr ?_,?_⟩
  · apply U.eventually_mono u.sites
    intro j hj
    exact (V₁ j).eventually_mono (z.active j hj.1).sites
      fun l ht => ⟨ht.1,(show l < j from ht.2).trans (show j < i from hj.2)⟩
  intro l hl
  apply (Ideal.fubini_eventually_iff _ _ _).mpr
  exact U.eventually_mono (U.eventually_and u.sites (u.finalSeg _ hl))
    fun j hj => (z.active j hj.1.1).finalSeg _ hj.2

end InfinitaryCombinatorics.PCF
