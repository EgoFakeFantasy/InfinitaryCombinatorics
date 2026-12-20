import InfinitaryCombinatorics.InnerModel.Spectrum.Extension

/-! # The length over a large constant fibre

The same factor may occur many times. Progressivity bounds the range
of a section on the fibre, so constant values there suffice.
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
set_predicate ConstantOn / constantOn_m (D x f) in M using I :=
  ⟪∀ i ∈ D, Formula.satisfies_orderedPairMem_iff(i,x,f)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ X a F μ D U x : M.Domain}

theoremₛ constantRow (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (space : Space I κ X a F)
    (fibre : Fibre I X a μ D) (xm : M.mem x μ) :
    ∃ f, M.mem f F ∧ ConstantOn I D x f := by
  obtain_dep ⟨p, pn, entry⟩ := fn0_constant_l K (A := D) xm
  obtain_dep ⟨f, fm, same⟩ := extend C hw ord lab space (f := p) (D := D) (by
    intro i id r ir
    obtain rfl := lab.1.1.2 i μ r ((fibre i).mp id).2 ir
    exact ⟨x, xm, (entry i x).mpr ⟨id, rfl⟩⟩)
  refine ⟨f, fm, ?_⟩
  intro i id
  obtain_dep ⟨y, _, iy⟩ := ((space f).mp fm).1.2.2 i ((fibre i).mp id).1
  obtain rfl := ((entry i y).mp (same i id y iy)).2
  exact iy

theoremₛ coordinateScale (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (fibre : Fibre I X a μ D) (proper : Proper_d U) (du : M.mem D U) :
    ViaScale I U F μ := by
  obtain_dep ⟨i, id⟩ := proper D du
  have im := ((fibre i).mp id).2
  have reg := (lab.2 i μ im).2
  obtain_dep ⟨d, dm, size⟩ := prog i μ im
  let φ : BinarySchema 1 := ⟨closedₛ constantOn_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => D, fun _ => D⟩
  have read x f : φ.denote ρ x f ↔ ConstantOn I D x f := readₛ constantOn_sat_l I ..
  obtain_dep ⟨S, fn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := μ) (Y := F) (by
    intro x xm
    obtain_dep ⟨f, fm, eq⟩ := constantRow C hw ord lab space fibre xm
    exact ⟨f, fm, (read x f).mpr eq⟩)
  have value x f (xf : M.PairMember I x f S) j (jd : M.mem j D) y
      (jy : M.PairMember I j y f) : y = x :=
    ((space f).mp (fn.output_mem_of_pairMember xf)).1.1.2 j y x jy
      ((read x f).mp (pick x f xf) j jd)
  refine ⟨S, fn, ?_, ?_⟩
  · intro x y f g xy xf yg
    refine ⟨D, du, ?_⟩
    intro j jd u v ju jv
    rw [value x f xf j jd u ju, value y g yg j jd v jv]
    exact xy
  intro f fm
  have row := (space f).mp fm
  obtainₛ R, ran := ⟪ranₛ(f)⟫ via Z, row.1
  obtain_dep ⟨x, xm, high⟩ := boundInside C reg dm
    (ZF.range_size_l I Z (reg.1.1.mem dm) size row.1 ran)
  obtain_dep ⟨g, _, xg⟩ := fn.2.2 x xm
  refine ⟨x, g, xg, D, du, ?_⟩
  intro j jd u v ju jv
  rw [value x g xg j jd v jv]
  exact high u ((ran u).mpr ⟨j, ju⟩) (row.2 j μ u ((fibre j).mp jd).2 ju)

end InfinitaryCombinatorics.DoddJensen.Spectrum
