import InfinitaryCombinatorics.InnerModel.Spectrum.LengthStep

/-! # True cofinality without covering

For a regular product converging to a singular μ along an ultrafilter,
a cofinal chain exists in ZFC. Its length is regular and strictly
above μ. The proof of existence does not use an upper bound from SSH.
-/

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
variable {w μ δ X a U F t : M.Domain}

theoremₛ improveList (hw : M.IsOmega w) (cm : M.IsCardinal I μ)
    (wm : M.mem w μ) (space : Space I μ X a F)
    (ultra : Maximal_d X U) (sees : Sees I μ a U)
    (directed : Directed I μ a F) (ot : M.IsOrdinal t)
    (list : ListBound I U F t) (least : ∀ i, M.mem i t → ¬ ListBound I U F i) :
    ViaScale I U F t := by
  obtain_dep ⟨E, en, co⟩ := list
  let φ : BinarySchema 3 := ⟨closedₛ listStep_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases U (Fin.cases F (fun _ => E)), fun _ => E⟩
  have read r g : φ.denote ρ r g ↔ ListStep I U F E r g := readₛ listStep_sat_l I ..
  obtain_dep ⟨S, fn, pick⟩ := chooseSections C hw ot φ ρ (F := F)
    (fun r g h => ((read r g).mp h).1) (by
      intro i R it history
      obtain_dep ⟨g, step⟩ := listStepExists C hw cm wm space ultra sees directed en it
        (least i it) history
      exact ⟨g, (read R g).mpr step⟩)
  refine ⟨S, fn, ?_, ?_⟩
  · intro i j f g ij fi gj
    obtain_dep ⟨r, rr, step⟩ := pick j g gj
    exact ((read r g).mp step).2.1 i f ((rr.2 i f).mpr ⟨ij, fi⟩)
  intro f fm
  obtain_dep ⟨j, p, jp, fp⟩ := co f fm
  have jt := en.input_mem_of_pairMember jp
  obtain_dep ⟨g, gm, jg⟩ := fn.2.2 j jt
  obtain_dep ⟨r, rr, step⟩ := pick j g jg
  have dom := (rr.isSetFunctionFromTo fn (ot.transitive j jt)).2.1
  exact ⟨j, g, jg, viaTrans C cm.1 ultra.1 ((space p).mp (en.output_mem_of_pairMember jp))
    ((space g).mp gm) fp (((read r g).mp step).2.2 j p dom jp)⟩

theoremₛ regularLength (hw : M.IsOmega w) (ord : M.IsOrdinal μ)
    (space : Space I μ X a F) (fil : IsFilter_d X U) (inf : M.IsInfiniteCardinal I w t)
    (sc : ViaScale I U F t) (least : ∀ i, M.mem i t → ¬ ListBound I U F i) :
    M.IsCofinality I t t := by
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf
  refine ⟨inf.1, lim.hasCofinalOrdinalSequence_self Z I, ?_⟩
  rintro j ⟨q, seq⟩
  rcases KP.ordinal_trichotomy_l K inf.1.1 seq.isIncreasing.1.1.1 with eq | tj | jt
  · exact Or.inl eq
  · exact Or.inr tj
  obtain_dep ⟨S, fn, inc, high⟩ := sc
  have qn := seq.isSetFunctionFromTo
  obtainₛ T, tn, graph := ⟪S ∘ q⟫ via qn, fn
  refine (least j jt ⟨T, tn, ?_⟩).elim
  intro f fm
  obtain_dep ⟨i, g, ig, fg⟩ := high f fm
  obtain_dep ⟨R, ran, un⟩ := seq.isLimit.2.2
  obtain_dep ⟨y, yr, iy⟩ := (un i).mp (fn.input_mem_of_pairMember ig)
  obtain_dep ⟨x, xy⟩ := (ran y).mp yr
  obtain_dep ⟨p, pm, yp⟩ := fn.2.2 y (qn.output_mem_of_pairMember xy)
  exact ⟨x, p, (graph x p).mpr ⟨qn.input_mem_of_pairMember xy, y, xy, yp⟩,
    viaTrans C ord fil ((space g).mp (fn.output_mem_of_pairMember ig)) ((space p).mp pm)
      fg (inc i y g p iy ig yp)⟩

theoremₛ ultraLength (hw : M.IsOmega w) (cm : M.IsCardinal I μ)
    (cf : M.IsCofinality I δ μ) (dm : M.mem δ μ) (lab : Labels I w μ X a)
    (space : Space I μ X a F) (ultra : Maximal_d X U) (sees : Sees I μ a U) :
    ∃ t, M.IsInfiniteCardinal I w t ∧ M.IsCofinality I t t ∧ M.mem μ t ∧ ViaScale I U F t := by
  have wm := dj_singular_uncountable_l Z hw (μ := μ) ⟨cm, δ, dm, cf⟩
  have directed := diagonalUpper C hw cf dm lab space
  obtain_dep ⟨t, inf, list, least⟩ := leastLength C cm wm space ultra.1 ultra.2.1 sees directed
  have sc := improveList C hw cm wm space ultra sees directed inf.1.1 list least
  exact ⟨t, inf, regularLength C hw cm.1 space ultra.1 inf sc least,
    longList C cm.1 space ultra.1 ultra.2.1 sees directed inf.1.1 list, sc⟩

end InfinitaryCombinatorics.DoddJensen.Spectrum
