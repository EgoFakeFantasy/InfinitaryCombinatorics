import InfinitaryCombinatorics.PCF.FiberTriangleLift

/-!
# Marginal tail and generator tests against arbitrary cut-dependent assignments
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem clubTriangle.eventually (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    {A : Point δ × Point δ → Prop} (h : ∀ i, ∀ U ∈ P i, U.Eventually fun j => A (i,j)) :
    (clubTriangle P hd hu).Eventually A := by
  change (cutFiberIdeal P hd hu).Eventually fun x =>
    x.law.Eventually fun j => A (x.site,j)
  exact (cutFiberIdeal P hd hu).eventually_of_forall fun x => h x.site x.law x.valid

theorem ClubPressure.triangle_tail (w : ClubPressure E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (g : Point δ → Point δ) :
    (clubTriangle P hd hu).Eventually fun x =>
      x.2 ∈ E ∧ x.2 < x.1 ∧ (g x.1 < x.1 → g x.1 < x.2) := by
  apply clubTriangle.eventually
  intro i U hU
  have v := w.cut i U hU
  by_cases hi : g i < i
  · exact U.eventually_mono (U.eventually_and v.sites (v.finalSeg (g i) hi))
      fun _ hx => ⟨hx.1.1,hx.1.2,fun _ => hx.2⟩
  exact U.eventually_mono v.sites fun _ hx => ⟨hx.1,hx.2,fun h' => (hi h').elim⟩

theorem CutRowData.negative (h : CutRowData k μ G C) (hv : V.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k n) V) (length τ))
    (hm : ν < τ) : V.Eventually fun j => (j,n) ∉ G ν := by
  have hp (x : Point δ × ℕ) := (h.size x.1).trans (base_lt_horizontalRow k x.2 x.1)
  exact ((h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) hp hv.1 (fun j => (j,n))).mp ht).2 ν hm

end InfinitaryCombinatorics.PCF
