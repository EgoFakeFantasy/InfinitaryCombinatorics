import InfinitaryCombinatorics.InnerModel.Spectrum.Markers
import InfinitaryCombinatorics.InnerModel.Spectrum.Statements

/-! # The spectrum has the size of the range

If there is no accumulation point the two sets agree. Otherwise the
range is infinite. Encode the two sorts of values by two distinct
natural numbers and the labels with one extra upper endpoint.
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
variable {w κ X a F P R μ : M.Domain}

theoremₛ countSpectrum (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (ran : M.IsRangeOf I R a)
    (values : ∀ τ, M.mem τ P → Expected I a τ) (acc : Accumulates I a μ) :
    M.CardinalLessOrEqual I P R := by
  obtain_dep ⟨θ, card, bij⟩ := ZFC.cardinal_rep_l I C R
  obtain_dep ⟨_, lr⟩ := bij
  obtain_dep ⟨_, rl⟩ := (show M.Equinumerous I θ R from ⟨_, lr⟩).symm Z I
  obtain_dep ⟨_, wr⟩ := infiniteRange C hw ran acc
  have inf : M.IsInfiniteCardinal I w θ :=
    ⟨card, ZF.exists_compositionInjection Z I wr rl.1⟩
  obtainₛ N, one := ⟪{κ}⟫ via Z
  obtainₛ Q, un := ⟪R ∪ N⟫ via Z
  have add x : M.mem x Q ↔ M.mem x R ∨ x = κ :=
    (un x).trans (or_congr_right (one x))
  have small := ZF.infinite_insert_l I Z hw inf (show M.CardinalLessOrEqual I R θ from
    ⟨_, rl.1⟩) add
  obtainₛ B, prod := ⟪w × Q⟫ using I via Z
  obtain_dep ⟨_, bl⟩ := ZF.infinite_product_l I Z hw inf inf.2 small prod
  obtain_dep ⟨z, zw⟩ := (hw.isLimitOrdinal K).2.1
  obtain_dep ⟨t, tw, zt⟩ := (hw.isLimitOrdinal K).2.2 z zw
  have ne : z ≠ t := fun e => KP.mem_irrefl_d K t (e ▸ zt)
  let φ : BinarySchema 4 := ⟨closedₛ mark_m (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 1) .newest⟩
  let ρ : Env M 4 :=
    ⟨Fin.cases a (Fin.cases Q (Fin.cases z (fun _ => t))), fun _ => a⟩
  have read x p : φ.denote ρ x p ↔ Mark I a Q z t x p := readₛ mark_sat_l I Z.1 ..
  have sub : M.MemberSubset R Q := fun x m => (add x).mpr (Or.inl m)
  obtain_dep ⟨G, fn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := P) (Y := B) (by
    intro x xp
    rcases values x xp with fac | ⟨m, ac, next⟩
    · obtain ⟨p, edge⟩ := I.total z x
      exact ⟨p, (prod p).mpr ⟨z, zw, x, sub x ((ran x).mpr fac), edge⟩,
        (read x p).mpr (Or.inl ⟨fac, edge⟩)⟩
    obtain_dep ⟨r, mark⟩ := markerExists C ord lab ran add ac
    obtain ⟨p, edge⟩ := I.total t r
    exact ⟨p, (prod p).mpr ⟨t, tw, r, mark.1, edge⟩,
      (read x p).mpr (Or.inr ⟨m, r, ac, next, mark, edge⟩)⟩)
  have inj : M.IsSetInjectionFromTo I G P B :=
    ⟨fn, fun x y p xp yp => injectiveMark C ran sub ne ((read x p).mp (pick x p xp))
      ((read y p).mp (pick y p yp))⟩
  obtain_dep ⟨_, pl⟩ := ZF.exists_compositionInjection Z I inj bl
  exact ZF.exists_compositionInjection Z I pl lr.1

theoremₛ equalSize (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (ran : M.IsRangeOf I R a)
    (values : ∀ τ, M.mem τ P ↔ Expected I a τ) :
    M.Equinumerous I P R := by
  have rp : M.MemberSubset R P := fun r m => (values r).mpr (Or.inl ((ran r).mp m))
  apply ZF.equinumerous_of_cardinalLessOrEqual Z I _ (ZF.exists_inclusionInjection Z I rp)
  by_cases h : ∃ m, Accumulates I a m
  · obtain_dep ⟨m, acc⟩ := h
    exact countSpectrum C hw ord lab ran (fun x m => (values x).mp m) acc
  apply ZF.exists_inclusionInjection Z I
  intro x xp
  rcases (values x).mp xp with fac | ⟨m, acc, _⟩
  · exact (ran x).mpr fac
  exact (h ⟨m, acc⟩).elim

end InfinitaryCombinatorics.DoddJensen.Spectrum
