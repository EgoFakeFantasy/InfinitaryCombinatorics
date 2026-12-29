import InfinitaryCombinatorics.MAD.FiniteBlocksRB
import InfinitaryCombinatorics.MAD.ModuloSupportOrder
import InfinitaryCombinatorics.MAD.Spectrum

/-!
# Almost disjoint families on finite blocks

One finite-to-one witness works for all ordinary AD families. After
lifting a family of size continuum, extend it to a maximal family
modulo the given ideal. The size cannot increase in this last step.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal
open PcfProject.Ideal (finiteSet)

variable {J : SetIdeal ℕ}

/-- The same map witnesses both Rudin–Blass reductions and computes
the support of every inverse image. -/
theorem adMod_blocks_of_fsigma (h : FSigma J) (hj : Admissible J) :
    ∃ f : ℕ → ℕ, FiniteToOne f ∧ J.pushforward f = finiteSet ℕ ∧
      ∀ A : Set (Set ℕ), ADFamily A →
        ADMod J (Set.preimage f '' A) ∧ InjOn (Set.preimage f) A ∧
        #(Set.preimage f '' A) = #A ∧
        (generatedMod J (Set.preimage f '' A)).pushforward f = generatedIdeal A ∧
        RudinBlass (generatedIdeal A) (generatedMod J (Set.preimage f '' A)) ∧
        ∀ s : Set ℕ, supportMod J (Set.preimage f '' A) (f ⁻¹' s) =
          Set.preimage f '' {a ∈ A | (s ∩ a).Infinite} := by
  obtain ⟨f,hfin,hf⟩ := h.fin_rb hj
  refine ⟨f,hfin,hf,fun A ha => ?_⟩
  have ad := (adMod_fin A).mpr ha
  have gen := (generatedMod_pushforward hf A).trans (generatedMod_fin A)
  exact ⟨ad.preimage hf,ad.preimage_injOn hf,ad.preimage_card hf,gen,
    ⟨f,hfin,gen⟩,supportMod_preimage hf A⟩

/-- A countably infinite starting family for constructions modulo J. -/
theorem exists_countable_infinite_adMod_of_fsigma (h : FSigma J) (hj : Admissible J) :
    ∃ A : Set (Set ℕ), A.Countable ∧ A.Infinite ∧ ADMod J A := by
  obtain ⟨M,hm,_⟩ := spectrum_max.1
  let e := hm.1.1.natEmbedding M
  let g (n : ℕ) := (e n).val
  have inj : Function.Injective g := Subtype.val_injective.comp e.injective
  have sub : range g ⊆ M := range_subset_iff.mpr fun n => (e n).property
  obtain ⟨f,_,_,liftAD⟩ := adMod_blocks_of_fsigma h hj
  obtain ⟨ad,hi,_⟩ := liftAD (range g) (ADFamily.mono hm.1.2 sub)
  exact ⟨_,(countable_range g).image (Set.preimage f),
    (infinite_range_of_injective inj).image hi,ad⟩

/-- Maximality is obtained by extension after the block construction. -/
theorem exists_continuum_maximalMod_of_fsigma (h : FSigma J) (hj : Admissible J) :
    ∃ A : Set (Set ℕ), MaximalMod J A ∧ #A = 𝔠 := by
  obtain ⟨M,hm,hc⟩ := spectrum_max.1
  obtain ⟨f,_,_,liftAD⟩ := adMod_blocks_of_fsigma h hj
  obtain ⟨ad,_,card,_⟩ := liftAD M hm.1.2
  obtain ⟨A,sub,hmax⟩ := ad.extend
  refine ⟨A,hmax,le_antisymm ?_ ((card.trans hc).ge.trans (mk_le_mk_of_subset sub))⟩
  simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le A

end InfinitaryCombinatorics.MADTheory
