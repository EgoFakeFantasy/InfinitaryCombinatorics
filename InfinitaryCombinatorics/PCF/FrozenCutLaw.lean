import InfinitaryCombinatorics.PCF.FrozenCutIncidence

/-!
# Arbitrary moving rows on the original proper ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
/-- This is an equivalence on the *same* proper ideal, not just a
cofinality bound or an assertion about possible ultrafilter values. -/
theorem FrozenTrace.transport (p : FrozenTrace k G C i D) (h : CutRowData k μ G C)
    (hI : ∀ z, #I < rowArray k z) (hK : K.IsProper)
    (he : K.Eventually fun l => e l ∈ cutSlice C i D)
    (hco : ∀ t < i, K.Eventually fun l => t < e l) (v : I → ℕ) (τ : Cardinal.{u}) :
    HasTrueCofinality (frame (fun l => horizontalRow k (v l) (e l)) K) (length τ) ↔
      HasTrueCofinality (frame (fun l => horizontalRow k (v l) i) K) (length τ) := by
  have heq (ν : Cardinal.{u}) : K.Eventually fun l =>
      ((e l,v l) ∈ G ν ↔ (i,v l) ∈ G ν) := by
    obtain ⟨t,ht,hm⟩ := p.synchronize h ν
    exact K.eventually_mono (K.eventually_and he (hco t ht)) fun l hl =>
      hm _ hl.1 hl.2 (v l)
  simpa only [Ideal.pushforward_id] using
    h.system.readout_transport (τ := τ) (rowArray_regular h.aleph)
      (rowArray_progressive h.aleph h.size) hI hI hK id (fun l => (e l,v l))
      (fun l => (i,v l)) heq

end InfinitaryCombinatorics.PCF
