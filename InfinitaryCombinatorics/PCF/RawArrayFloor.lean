import InfinitaryCombinatorics.PCF.RawCutSource

/-!
# Arbitrary proper products along a cut lie above the base
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
/-- The first-coordinate marginal goes up to j from below, and
each pair on the given large set belongs to the retained stripe. -/
structure StripeLaw (X : Set (Point δ)) (d : ℕ) (j : Point δ)
    (K : Ideal I) (r : I → Point δ × ℕ) : Prop where
  proper : K.IsProper
  sites : K.Eventually fun l => (r l).1 ∈ X ∧ (r l).1 < j ∧ ((r l).2 = 0 ∨ d < (r l).2)
  cofinal : ∀ z < j, K.Eventually fun l => z < (r l).1

theorem CutLaw.stripe (hU : CutLaw X j U) {v : Point δ → ℕ}
    (hv : ∀ l ∈ X, v l = 0 ∨ d < v l) : StripeLaw X d j U (fun l => (l,v l)) :=
  ⟨hU.ultra.1,U.eventually_mono hU.sites fun l hl => ⟨hl.1,hl.2,hv l hl.1⟩,hU.finalSeg⟩

theorem StripeLaw.lower (p : StripeLaw X d j K r) (h : CutRowData k μ G C)
    (hI : ∀ z, #I < rowArray k z) (hx : j ∈ StrictLimitPoints X)
    (ht : HasTrueCofinality (frame (rowArray k ∘ r) K) (length ν)) :
    k j < ν := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hx)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large j)
  have hr (l) : ((rowArray k ∘ r) l).IsRegular := rowArray_regular h.aleph _
  have hn := true_length_regular hr p.proper ht
  refine lt_of_le_of_ne (le_of_not_gt ?_) (fun heq => hs.not_isRegular (heq.symm ▸ hn))
  intro hy
  obtain ⟨t,ht',hle⟩ := h.continuous j hl _ hy
  obtain ⟨W,hw,he⟩ := exists_ultrafilterDual_ideal_extending _ p.proper
  have hv := h.system.readout_extend (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) hI p.proper hw.1 he r ht
  have ha : OnSupport (rowArray k ∘ r) {l | t < (r l).1} ν :=
    ⟨W,hw,fun hh => (hw.small_iff_not_eventually _).mp hh (he _ (p.cofinal _ ht')),hv⟩
  obtain ⟨l,hl',hb⟩ := ha.lower hr
  exact hb.not_gt (hle.trans ((h.strict hl').trans
    (base_lt_horizontalRow k (r l).2 (r l).1)))

end InfinitaryCombinatorics.PCF
