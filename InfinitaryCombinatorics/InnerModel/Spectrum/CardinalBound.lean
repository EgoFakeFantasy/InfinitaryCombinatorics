import InfinitaryCombinatorics.InnerModel.Spectrum.Realization
import YesMetaZFC.SetTheory.Card.CantorBernstein

/-! # Collecting the whole spectrum and testing whether the range is infinite -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ X a F P R μ : M.Domain}

theoremₛ limitSubset (ord : M.IsOrdinal κ) (lab : Labels I w κ X a)
    (acc : Accumulates I a μ) : M.MemberSubset μ κ := by
  intro x xm
  obtain_dep ⟨_, r, ir, xr, _⟩ := acc.2.2 x xm
  exact ord.transitive r (lab.1.output_mem_of_pairMember ir) x xr

/-- The spectrum exists as a set before invoking any covering or scale
existence hypothesis. A strict chain witnessed by a proper filter is
injective into the product. -/
theoremₛ collectSpectrum (w : M.Domain) (space : Space I κ X a F) :
    ∃ P, ∀ τ, M.mem τ P ↔ On I w X F X τ := by
  obtain_dep ⟨t, next⟩ := ZF.exists_hartogsNumber Z I F
  obtainₛ P, cut := ⟪τ ∈ t | On(w,X,F,X,τ)⟫ via Z using I
  refine ⟨P, fun τ => (cut τ).trans ⟨And.right, fun h => ⟨?_, h⟩⟩⟩
  obtain_dep ⟨_, reg, U, ultra, _, S, fn, inc, _⟩ := h
  refine (next.2 τ reg.1.1).mpr ⟨S, fn, ?_⟩
  intro i j f edge edge'
  have no := viaIrrefl C ultra.1 ultra.2.1 ((space f).mp (fn.output_mem_of_pairMember edge))
  rcases reg.1.1.compare_eq_l Z.1 (fn.input_mem_of_pairMember edge)
      (fn.input_mem_of_pairMember edge') with eq | ij | ji
  · exact eq
  · exact (no (inc i j f f ij edge edge')).elim
  exact (no (inc j i f f ji edge' edge)).elim

/-- A strict accumulation point supplies at least ω distinct factors,
even if the original presentation has very large fibres. -/
theoremₛ infiniteRange (hw : M.IsOmega w) (ran : M.IsRangeOf I R a)
    (acc : Accumulates I a μ) : M.CardinalLessOrEqual I w R := by
  obtainₛ B, sep := ⟪x ∈ R | x ∈ μ⟫ via Z
  have lim := limitOrdinal C acc
  have co : M.IsCofinalSubset B μ := by
    refine ⟨lim, fun x m => ((sep x).mp m).2, fun x => ⟨?_, ?_⟩⟩
    · intro xm
      obtain_dep ⟨i, r, ir, xr, rm⟩ := acc.2.2 x xm
      exact ⟨r, (sep r).mpr ⟨(ran r).mpr ⟨i, ir⟩, rm⟩, xr⟩
    rintro ⟨r, rb, xr⟩
    exact lim.1.transitive r ((sep r).mp rb).2 x xr
  obtain_dep ⟨δ, cf⟩ := ZF.cofinality_exists_l I Z lim
  obtain_dep ⟨q, seq, inB⟩ := ZF.cofinal_subset_sequence_l I Z cf co
  have sub := hw.subset_limitOrdinal K (seq.length_isLimitOrdinal Z)
  obtainₛ _, inc := ⟪w ↪ δ⟫ using I via sub
  have inj := seq.isSetInjectionFromTo Z I
  have into : M.IsSetInjectionFromTo I q δ R := by
    refine ⟨⟨inj.1.1, inj.1.2.1, ?_⟩, inj.2⟩
    intro j jd
    obtain_dep ⟨x, _, jx⟩ := inj.1.2.2 j jd
    exact ⟨x, ((sep x).mp (inB j x jx)).1, jx⟩
  exact ZF.exists_compositionInjection Z I inc into

end InfinitaryCombinatorics.DoddJensen.Spectrum
