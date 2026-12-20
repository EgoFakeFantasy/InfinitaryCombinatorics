import InfinitaryCombinatorics.InnerModel.Spectrum.UltraLength
import InfinitaryCombinatorics.InnerModel.Spectrum.Statements
import InfinitaryCombinatorics.InnerModel.Spectrum.CompleteCuts

/-! # From the spectrum or the initial generators to pseudopowers

The upper bound only requires the two tests on the entire product.
For the converse direction of the representation formula the product,
its ultrafilter and a cofinal chain are all constructed in ZFC.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

/-- It is enough to test progressive products on labels below a singular
cardinal. No cofinality assumption is imposed on the set of labels. -/
def SuccessorBound (I : kpair_convention_l.Interpretation M) : Prop :=
  ∀ {w μ θ X a F τ}, M.IsOmega w → M.IsSingularCardinal I μ →
    M.IsHartogsNumber I θ μ → Labels I w μ X a → Progressive I X a →
    Space I μ X a F → On I w X F X τ → M.MemberSubset τ θ

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w μ δ θ X a F τ U : M.Domain}

theoremₛ boundOfSpectrum (law : SpectrumLaw I) : SuccessorBound I := by
  intro w μ θ X a F τ hw sing next lab prog space poss
  have mt := (next.2 μ sing.1.1).mpr (ZF.exists_inclusionInjection Z I (source := μ) (fun _ h => h))
  have expect := (law w μ X a F τ hw sing.1.1 lab prog space).mp poss
  rcases expect with ⟨i, it⟩ | ⟨ν, acc, succ⟩
  · exact next.1.transitive τ (next.1.transitive μ mt τ (lab.1.output_mem_of_pairMember it))
  have sub : M.MemberSubset ν μ := by
    intro x m
    obtain_dep ⟨i, r, ir, xr, _⟩ := acc.2.2 x m
    exact sing.1.1.transitive r (lab.1.output_mem_of_pairMember ir) x xr
  intro x xt
  have ox := succ.1.mem xt
  obtain_dep ⟨_, inj⟩ := (succ.2 x ox).mp xt
  obtainₛ _, inc := ⟪ν ↪ μ⟫ using I via sub
  exact (next.2 x ox).mpr (ZF.exists_compositionInjection Z I inj inc)

theoremₛ boundOfGenerators (law : GeneratorLaw I) : SuccessorBound I := by
  intro w μ θ X a F τ hw sing next lab prog space poss
  have info := successorInfo C hw sing next
  have mt := (next.2 μ sing.1.1).mpr (ZF.exists_inclusionInjection Z I (source := μ) (fun _ h => h))
  have cut : AtMost I X a θ X := by
    intro i
    refine ⟨fun ix => ⟨ix, ?_⟩, And.left⟩
    obtain_dep ⟨r, rm, ir⟩ := lab.1.2.2 i ix
    exact ⟨r, ir, next.1.transitive r (next.1.transitive μ mt r rm)⟩
  have gen := (law w μ X a F θ X hw sing.1.1 lab prog space info.1 info.2 cut).1
  obtainₛ E, empty := ⟪∅[M]⟫
  have diff i : M.mem i E ↔ M.mem i X ∧ ¬ M.mem i X :=
    ⟨fun m => (empty i m).elim, fun h => (h.2 h.1).elim⟩
  refine (gen X E (fun _ h => h) diff).mpr ?_ τ poss
  rintro ρ ⟨_, _, V, ultra, ev, _⟩
  obtain_dep ⟨j, je⟩ := ultra.2.1 E ev
  exact (empty j je).elim

theoremₛ exactOfBound (bnd : SuccessorBound I) (hw : M.IsOmega w)
    (cm : M.IsCardinal I μ) (cf : M.IsCofinality I δ μ) (dm : M.mem δ μ)
    (next : M.IsHartogsNumber I θ μ) (lab : Labels I w μ X a)
    (prog : Progressive I X a) (space : Space I μ X a F)
    (ultra : Maximal_d X U) (sees : Sees I μ a U) :
    ViaScale I U F θ := by
  obtain_dep ⟨t, inf, reg, mt, sc⟩ := ultraLength C hw cm cf dm lab space ultra sees
  have le := bnd hw ⟨cm, δ, dm, cf⟩ next lab prog space
    (τ := t) ⟨inf, reg, U, ultra, ultra.1.2.1, sc⟩
  rcases KP.ordinal_trichotomy_l K inf.1.1 next.1 with eq | h | h
  · exact eq ▸ sc
  · exact (ZF.cardinal_not_le_member_l I Z inf.1 mt ((next.2 t inf.1.1).mp h)).elim
  exact (KP.mem_irrefl_d K θ (le θ h)).elim

theoremₛ extendSees {V} (ext : M.MemberSubset U V) (sees : Sees I μ a U) :
    Sees I μ a V := by
  intro ξ xm
  obtain_dep ⟨Y, yu, high⟩ := sees ξ xm
  exact ⟨Y, ext Y yu, high⟩

theoremₛ ppOfBound (bnd : SuccessorBound I) : PpLaw I := by
  intro w μ δ θ ρ τ hw cm cf dm next cr rm
  constructor
  · rintro ⟨_, reg, X, a, U, F, _, size, lab, _, co, prog, fil, proper, sees, space, sc⟩
    obtain_dep ⟨V, ultra, ext⟩ := uf_extend_l C hw fil proper
    have ev := extendSees C ext sees
    have info := successorInfo C hw (μ := μ) ⟨cm, δ, dm, cf⟩ next
    exact ⟨cofinalityBound C cf cr.1 lab co size,
      Products.unique C cm.1 space ultra.1 ultra.2.1 reg info.2 (transferScale C ext sc)
        (exactOfBound C bnd hw cm cf dm next lab prog space ultra ev)⟩
  rintro ⟨dr, rfl⟩
  obtain_dep ⟨X, a, sub, ⟨_, xd⟩, lab, sorted, co, prog⟩ := sortedFactors C hw cm cf dm
  obtainₛ _, inc := ⟪δ ↪ ρ⟫ using I via dr
  obtain_dep ⟨_, seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨U, fil, proper, sees⟩ := labelFilter C seq.isLimitOrdinal lab co
  obtain_dep ⟨V, ultra, ext⟩ := uf_extend_l C hw fil proper
  have ev := extendSees C ext sees
  obtain_dep ⟨F, space⟩ := spaceExists C μ X a
  have info := successorInfo C hw (μ := μ) ⟨cm, δ, dm, cf⟩ next
  exact ⟨info.1, info.2, X, a, V, F, sub, ZF.exists_compositionInjection Z I xd inc,
    lab, sorted, co, prog, ultra.1, ultra.2.1, ev, space,
    exactOfBound C bnd hw cm cf dm next lab prog space ultra ev⟩

theoremₛ spectra_pp_derives : Derives ZFC (implication spectra pseudopowers) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, spectra_iff_models Z, pp_iff_models Z]
  exact fun law => ppOfBound C (boundOfSpectrum C law)

theoremₛ generators_pp_derives : Derives ZFC (implication generators pseudopowers) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, generators_iff_models Z, pp_iff_models Z]
  exact fun law => ppOfBound C (boundOfGenerators C law)

end InfinitaryCombinatorics.DoddJensen.Spectrum
