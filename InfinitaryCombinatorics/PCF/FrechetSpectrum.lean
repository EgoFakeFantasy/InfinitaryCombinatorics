import InfinitaryCombinatorics.PCF.NormalSpectrum

/-!
# A two-sided spectral test on a prescribed ideal

Concentrating on an upper generator and avoiding every lower
generator in the relevant support gives bounds for *each*
ultrafilter extension. In the collapsed interval the original
ideal itself carries a true scale.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {K : Ideal I}
  {σ τ : Cardinal.{u}} {E : Set I} {B : Cardinal.{u} → Set I}

/-- A spectral interval, with a genuine true cofinality required
on the original ideal whenever the two endpoints coincide. -/
def SpectralTrace (a : I → Cardinal.{u}) (K : Ideal I) (σ τ : Cardinal.{u}) : Prop :=
  (∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
    ∀ ν, HasTrueCofinality (frame a V) (length ν) → σ ≤ ν ∧ ν ≤ τ) ∧
  (σ = τ → HasTrueCofinality (frame a K) (length τ))

theorem spectralTrace_of_tests (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hB : ∀ ν, Generates a ν (B ν))
    (hk : K.IsProper) (he : K.Eventually E)
    (ht : K.Eventually (B τ))
    (hl : ∀ ν < σ, OnSupport a E ν → K.Small (B ν)) :
    SpectralTrace a K σ τ := by
  have hb (V : Ideal I) (hv : V.IsUltrafilterDual) (hle : K.Le V) (ν)
      (htcf : HasTrueCofinality (frame a V) (length ν)) : σ ≤ ν ∧ ν ≤ τ := by
    have hne {A : Set I} (h : K.Eventually A) : ¬ V.Small A :=
      fun hs => (hv.small_iff_not_eventually A).mp hs (hle _ h)
    refine ⟨le_of_not_gt fun h => ?_, Order.lt_succ_iff.mp
      ((cofBelow_iff a htcf _).mp ((hB τ).small V hv (hne ht)))⟩
    exact ultra_generator hr hp (hB ν) hv htcf
      (hle _ (hl ν h ⟨V,hv,hne he,htcf⟩))
  refine ⟨hb,fun h => ((hB τ).tcf_of_eventually hr hp hk ?_ ht).2⟩
  intro A ha
  by_contra hn
  obtain ⟨V,hv,hle,hA⟩ := (SetIdeal.positive_iff_ultra K {i | A i}).mp hn
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed hr hv
  exact ((cofBelow_iff a hν τ).mp
    (ha V hv (fun hs => (hv.small_iff_not_eventually A).mp hs hA))).not_ge
      (h.symm.le.trans (hb V hv hle ν hν).1)

end InfinitaryCombinatorics.PCF
