import InfinitaryCombinatorics.InnerModel.Spectrum.Accumulation
import InfinitaryCombinatorics.InnerModel.Spectrum.Extension

/-! # Restoring all coordinates of a product

Pass from the scale on a filter member D to the entire domain. Choose
one extension at each level. To test cofinality, restrict an arbitrary
section back to D.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

variable (I : kpair_convention_l.Interpretation M) in
set_predicate LiftLevel / liftLevel_m (D S j g) in M using I :=
  ⟪∃ f, Formula.satisfies_orderedPairMem_iff(j,f,S) ∧ Agrees(D,f,g)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ X a F μ D b U H S θ : M.Domain}

theoremₛ restore (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (ord' : M.IsOrdinal μ) (lab : Labels I w κ X a) (space : Space I κ X a F)
    (fil : IsFilter_d X U) (du : M.mem D U) (res : M.IsRestrictionOf I b a D)
    (low : Labels I w μ D b) (sp : Space I μ D b H) (chain : Chain I U H θ S) :
    ViaScale I U F θ := by
  let φ : BinarySchema 2 := ⟨closedₛ liftLevel_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases D (fun _ => S), fun _ => S⟩
  have read j g : φ.denote ρ j g ↔ LiftLevel I D S j g := readₛ liftLevel_sat_l I ..
  obtain_dep ⟨T, fn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := θ) (Y := F) (by
    intro j jt
    obtain_dep ⟨f, fh, jf⟩ := chain.1.2.2 j jt
    have row := (sp f).mp fh
    obtain_dep ⟨g, gf, ag⟩ := extend C hw ord lab space (f := f) (D := D) (by
      intro i id r ir
      obtain_dep ⟨x, _, ix⟩ := row.1.2.2 i id
      exact ⟨x, row.2 i r x ((res.2 _ _).mpr ⟨id, ir⟩) ix, ix⟩)
    exact ⟨g, gf, (read j g).mpr ⟨f, jf, ag⟩⟩)
  have step j g (jg : M.PairMember I j g T) := (read j g).mp (pick j g jg)
  refine ⟨T, fn, ?_, ?_⟩
  · intro i j y z ij iy jz
    obtain_dep ⟨f, fi, ag⟩ := step i y iy
    obtain_dep ⟨g, gj, bg⟩ := step j z jz
    exact viaAgree C fil du ag bg (chain.2.1 i j f g ij fi gj)
  intro f fm
  have row := (space f).mp fm
  obtainₛ p, rp := ⟪f ↾ D⟫ using I via Z
  have fp := rp.isSetFunctionFromTo row.1 (fil.1 D du)
  have good i r x (ir : M.PairMember I i r b) (ix : M.PairMember I i x p) :=
    row.2 i r x ((res.2 i r).mp ir).2 ((rp.2 i x).mp ix).2
  have pm : M.mem p H := by
    refine (sp p).mpr ⟨⟨fp.1, fp.2.1, ?_⟩, good⟩
    intro i id
    obtain_dep ⟨x, _, ix⟩ := fp.2.2 i id
    obtain_dep ⟨r, rm, ir⟩ := low.1.2.2 i id
    exact ⟨x, ord'.transitive r rm x (good i r x ir ix), ix⟩
  obtain_dep ⟨j, g, jg, pg⟩ := chain.2.2 p pm
  obtain_dep ⟨t, _, jt⟩ := fn.2.2 j (chain.1.input_mem_of_pairMember jg)
  obtain_dep ⟨g', jg', agree⟩ := step j t jt
  obtain rfl := chain.1.1.2 j g g' jg jg'
  have back : Agrees I D p f := fun i id x ix => (rp.2 i x).mpr ⟨id, ix⟩
  exact ⟨j, t, jt, viaAgree C fil du back agree pg⟩

theoremₛ limitScale (law : TailLaw I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (fil : IsFilter_d X U) (du : M.mem D U) (cut : Below I X a μ D)
    (acc : Accumulates I a μ) (sees : Sees I μ a U)
    (next : M.IsHartogsNumber I θ μ) : ViaScale I U F θ := by
  obtainₛ d, res := ⟪a ↾ D⟫ using I via Z
  obtain_dep ⟨low, co⟩ := restrictLabels C lab cut acc res
  obtain_dep ⟨⟨cm, δ, dm, cf⟩, size⟩ := singular C lab prog acc cut low co
  obtain_dep ⟨G, sp, _, sc⟩ := law w μ δ θ D d hw cm cf dm next size low co
  have sees' : Sees I μ d U := by
    intro ξ xm
    obtain_dep ⟨Y, yu, high⟩ := sees ξ xm
    obtain_dep ⟨B, bu, bd, by'⟩ := fil.2.2.2 D Y du yu
    refine ⟨B, bu, ?_⟩
    intro i ib
    obtain_dep ⟨r, ir, xr⟩ := high i (by' i ib)
    exact ⟨r, (res.2 _ _).mpr ⟨bd i ib, ir⟩, xr⟩
  obtain_dep ⟨T, chain⟩ := transfer C sees' sc
  exact restore C hw ord cm.1 lab space fil du res low sp chain

end InfinitaryCombinatorics.DoddJensen.Spectrum
