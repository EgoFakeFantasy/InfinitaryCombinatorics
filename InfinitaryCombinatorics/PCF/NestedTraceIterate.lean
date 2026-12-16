import InfinitaryCombinatorics.PCF.NestedTraceReadings

/-!
# Rereading a prefix column on any common accumulation set leaves its cut value unchanged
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
theorem TraceColumn.iterate (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (u : CutLaw (StrictLimitPoints E) i U) :
    HasTrueCofinality (frame p U) (length (p i)) := by
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed z.regular u.ultra
  have hf := fubini_tcf (a := horizontalRow k 0)
    (fun j => rowArray_regular h.aleph (j,0))
    (fun j => (h.size j).trans (base_lt_horizontalRow k 0 j))
    V₁ z.ultra z.reads u.ultra ht
  have he := unique_tcf _ hf (z.read w h (z.join u))
  exact he ▸ ht

theorem TraceColumn.bounded (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hS : S ⊆ StrictLimitPoints E) (hl : i ∈ StrictLimitPoints S) :
    HasTrueCofinality (frame p (cutWindow (S ∩ Iio i) i hl.1)) (length (p i)) := by
  obtain ⟨W,hW⟩ := prefix_cut_exists hl
  apply tcf_of_all_extensions z.regular z.width (cutWindow.positive hW hW.sites)
  intro Z hZ hz
  exact z.iterate w h ((cutWindow.law hZ hz Subset.rfl).1.enlarge hS)

theorem TraceColumn.actual_bounded (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hS : S ⊆ E) (hl : i ∈ StrictLimitPoints S) :
    HasTrueCofinality (frame (horizontalRow k 0) (cutWindow (S ∩ Iio i) i hl.1))
      (length (p i)) := by
  obtain ⟨W,hW⟩ := prefix_cut_exists hl
  apply tcf_of_all_extensions (fun j => rowArray_regular h.aleph (j,0))
    (fun j => (h.size j).trans (base_lt_horizontalRow k 0 j)) (cutWindow.positive hW hW.sites)
  intro Z hZ hz
  exact z.read w h ((cutWindow.law hZ hz Subset.rfl).1.enlarge hS)

end InfinitaryCombinatorics.PCF
