import InfinitaryCombinatorics.InnerModel.Spectrum.Labels
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # The least initial segment in an ultrafilter

Minimize inside the model. The ultrafilter either contains the last
fibre or contains the strict initial segment and sees all label tails.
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
set_predicate InCut / inCut_m (X a U μ) in M using I :=
  ⟪∃ D ∈ U, AtMost(X,a,μ,D)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ X a μ U B D : M.Domain}

include C in
theoremₛ alternative (ultra : Maximal_d X U) (sub : M.MemberSubset B X)
    (miss : ¬ M.mem B U) : ∃ A, M.mem A U ∧ ∀ i, M.mem i A → ¬ M.mem i B := by
  obtainₛ P, pow := ⟪𝒫(X)⟫ via Z
  obtainₛ A, sep := ⟪i ∈ X | i ∉ B⟫ via Z
  have au := (maximal_decides_d K pow ultra sub sep).resolve_left miss
  exact ⟨A, au, fun i h => ((sep i).mp h).2⟩

theoremₛ least (ord : M.IsOrdinal κ) (lab : Labels I w κ X a) (ultra : Maximal_d X U) :
    ∃ μ, M.IsOrdinal μ ∧ InCut I X a U μ ∧ Sees I μ a U := by
  let φ : UnarySchema 3 := ⟨closedₛ inCut_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases X (Fin.cases a (fun _ => U)), fun _ => U⟩
  have read t : φ.denote ρ t ↔ InCut I X a U t := readₛ inCut_sat_l I ..
  have top : AtMost I X a κ X := by
    intro i
    refine ⟨fun ix => ⟨ix, ?_⟩, And.left⟩
    obtain_dep ⟨r, rk, ir⟩ := lab.1.2.2 i ix
    exact ⟨r, ir, ord.transitive r rk⟩
  obtain_dep ⟨t, ot, h, min⟩ := ZF.ordinal_min_l Z φ ρ ord
    ((read κ).mpr ⟨X, ultra.1.2.1, top⟩)
  refine ⟨t, ot, (read t).mp h, ?_⟩
  intro ξ xt
  obtain_dep ⟨A, cut⟩ := initialExists C X a ξ
  have sub : M.MemberSubset A X := fun i m => ((cut i).mp m).1
  obtain_dep ⟨Y, yu, outside⟩ := alternative C ultra sub
    (fun au => min ξ xt ((read ξ).mpr ⟨A, au, cut⟩))
  refine ⟨Y, yu, ?_⟩
  intro i iy
  have ix := ultra.1.1 Y yu i iy
  obtain_dep ⟨r, rk, ir⟩ := lab.1.2.2 i ix
  refine ⟨r, ir, ?_⟩
  rcases KP.ordinal_trichotomy_l K (ot.mem xt) (ord.mem rk) with eq | lt | gt
  · subst r
    exact (outside i iy ((cut i).mpr ⟨ix, ξ, ir, fun _ m => m⟩)).elim
  · exact lt
  exact (outside i iy ((cut i).mpr ⟨ix, r, ir, (ot.mem xt).transitive r gt⟩)).elim

theoremₛ casesOfCut (hw : M.IsOmega w) (lab : Labels I w κ X a)
    (ultra : Maximal_d X U) (om : M.IsOrdinal μ) (cut : AtMost I X a μ D)
    (du : M.mem D U) (sees : Sees I μ a U) :
    (∃ B, M.mem B U ∧ Fibre I X a μ B) ∨
    (Accumulates I a μ ∧ ∃ B, M.mem B U ∧ Below I X a μ B) := by
  obtain_dep ⟨A, eq⟩ := fibreExists C X a μ
  by_cases au : M.mem A U
  · exact Or.inl ⟨A, au, eq⟩
  obtain_dep ⟨Y, yu, outside⟩ := alternative C ultra (fun i m => ((eq i).mp m).1) au
  obtain_dep ⟨T, tu, td, ty⟩ := ultra.1.2.2.2 D Y du yu
  obtain_dep ⟨B, low⟩ := belowExists C X a μ
  have bu := ultra.1.2.2.1 T B tu (by
    intro i it
    obtain_dep ⟨ix, r, ir, sub⟩ := (cut i).mp (td i it)
    refine (low i).mpr ⟨ix, r, ir, ?_⟩
    rcases KP.ordinal_trichotomy_l K (lab.2 i r ir).1.1.1 om with e | rm | mr
    · subst r
      exact (outside i (ty i it) ((eq i).mpr ⟨ix, ir⟩)).elim
    · exact rm
    exact (KP.mem_irrefl_d K μ (sub μ mr)).elim) (fun i m => ((low i).mp m).1)
  refine Or.inr ⟨⟨om, ?_, ?_⟩, B, bu, low⟩
  · obtain_dep ⟨i, ib⟩ := ultra.2.1 B bu
    obtain_dep ⟨_, r, ir, rm⟩ := (low i).mp ib
    obtain_dep ⟨x, xr⟩ := nonemptyCoordinate C hw lab ir
    exact ⟨x, om.transitive r rm x xr⟩
  intro ξ xm
  obtain_dep ⟨H, hu, high⟩ := sees ξ xm
  obtain_dep ⟨P, pu, pb, ph⟩ := ultra.1.2.2.2 B H bu hu
  obtain_dep ⟨i, ip⟩ := ultra.2.1 P pu
  obtain_dep ⟨r, ir, xr⟩ := high i (ph i ip)
  exact ⟨i, r, ir, xr, membersBelow C lab low (pb i ip) ir⟩

end InfinitaryCombinatorics.DoddJensen.Spectrum
