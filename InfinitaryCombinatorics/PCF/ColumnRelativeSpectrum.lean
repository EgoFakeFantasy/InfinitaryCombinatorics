import InfinitaryCombinatorics.PCF.RelativeFirstCut

/-!
# Exact spectrum below the top: the column on the trace and its accumulation points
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
theorem TraceColumn.lower (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hi : i ∈ StrictLimitPoints E) : horizontalRow k 0 i ≤ p i :=
  w.toTracePlateau.lower h.singular h.uncountable h.large h.below h.strict
    h.continuous h.system (isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ _) hi)) (z.active i hi) (z.reads i)

theorem TraceColumn.spectrum (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) (hs : S ⊆ StrictLimitPoints E) (hl : τ < μ) :
    OnSupport p S τ ↔ ∃ i ∈ S ∪ StrictLimitPoints S, p i = τ := by
  constructor
  · intro ht
    rcases ht.relative_first_cut h z.regular (fun j hj =>
      ((base_lt_horizontalRow k 0 j).trans_le (z.lower w h (hs hj))).le) hl he with
        ⟨i,hi,ht'⟩|⟨i,hi,U,u,ht'⟩
    · exact ⟨i,.inl hi,ht'⟩
    exact ⟨i,.inr hi,unique_tcf _ (z.iterate w h (u.enlarge hs)) ht'⟩
  rintro ⟨i,hi|hi,rfl⟩
  · exact subset_pcfClosure z.regular S hi
  obtain ⟨U,u⟩ := prefix_cut_exists hi
  exact AtTail.onSupport ⟨U,u,z.iterate w h (u.enlarge hs)⟩

theorem TraceColumn.actual_spectrum (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hs : S ⊆ E ∩ StrictLimitPoints E) :
    OnSupport (horizontalRow k 0) S τ ↔ OnSupport p S τ := by
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular h.aleph (j,0)
  have eq (U : Ideal (Point δ)) (hU : U.IsUltrafilterDual) (hS : ¬ U.Small S) :
      U.Eventually (fun j => p j = horizontalRow k 0 j) :=
    U.eventually_mono ((hU.small_or_compl_small _).resolve_left hS)
      (fun _ hj => z.own w h (hs hj).1 (hs hj).2)
  constructor
  · rintro ⟨V,hV,hS,hv⟩
    exact ⟨V,hV,hS,tcf_of_eventual_eq hr z.regular hV.1 (true_length_regular hr hV.1 hv)
      (V.eventually_mono (eq V hV hS) fun _ h' => h'.symm) hv⟩
  rintro ⟨V,hV,hS,hv⟩
  exact ⟨V,hV,hS,tcf_of_eventual_eq z.regular hr hV.1 (true_length_regular z.regular hV.1 hv)
    (eq V hV hS) hv⟩

end InfinitaryCombinatorics.PCF
