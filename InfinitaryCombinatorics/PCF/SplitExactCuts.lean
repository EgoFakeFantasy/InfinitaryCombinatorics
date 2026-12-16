import InfinitaryCombinatorics.PCF.SplitExactAssembly

/-!
# Exact landing equivalence and uniqueness at the original outer cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}

theorem SplitScales.cut_iff [Nonempty (Iio α)]
    (w : SplitScales J D E π s) (p : RowScale J f) :
    ScaleCut (J.fubini D) (flattenScale π s f) α g ↔
    ∃ z : Section a, ScaleCut J f α (sectionOrd z) ∧
      J.Eventually fun i => ScaleCut (D i) (s i) (z i) g := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := w.boundary p h
    exact ⟨z,w.outer h hz,w.inner_exact h hz⟩
  rintro ⟨z,ho,hi⟩
  exact w.assemble_exact ho hi

/-- If the outer exact cut was already specified, the recovered
inner cuts occur at precisely its coordinate indices modulo J. -/
theorem SplitScales.prescribed [Nonempty (Iio α)]
    (w : SplitScales J D E π s) (p : RowScale J f)
    (ho : ScaleCut J f α (sectionOrd z)) :
    ScaleCut (J.fubini D) (flattenScale π s f) α g ↔
      J.Eventually fun i => ScaleCut (D i) (s i) (z i) g := by
  refine ⟨fun h => ?_,w.assemble_exact ho⟩
  obtain ⟨y,hy,hc⟩ := (w.cut_iff p).mp h
  apply J.eventually_mono (J.eventually_and (ExactUpper.unique hy ho) hc)
  rintro i ⟨hi,ht⟩
  have he : y i = z i := Ordinal.ToType.mk.symm.injective (Subtype.ext hi)
  exact he ▸ ht

end InfinitaryCombinatorics.PCF
