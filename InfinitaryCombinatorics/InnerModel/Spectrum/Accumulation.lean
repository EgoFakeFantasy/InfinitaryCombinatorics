import InfinitaryCombinatorics.InnerModel.Spectrum.Labels
import YesMetaZFC.SetTheory.Card.Cofinality.SubsetSequence

/-! # Strict accumulation points of a progressive family are singular

Only the cofinal subset of labels below the point is used. The size
bound comes from any one factor below it.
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
variable {w κ X a μ D b : M.Domain}

theoremₛ limitOrdinal (acc : Accumulates I a μ) : M.IsLimitOrdinal μ := by
  refine ⟨acc.1, acc.2.1, ?_⟩
  intro x xm
  obtain_dep ⟨_, r, _, xr, rm⟩ := acc.2.2 x xm
  exact ⟨r, rm, xr⟩

theoremₛ limitCardinal (lab : Labels I w κ X a) (acc : Accumulates I a μ) :
    M.IsCardinal I μ := by
  refine ⟨acc.1, ?_⟩
  intro x xm eq
  obtain_dep ⟨i, r, ir, xr, rm⟩ := acc.2.2 x xm
  obtainₛ _, inj := ⟪r ↪ μ⟫ using I via (acc.1.transitive r rm)
  obtain_dep ⟨_, bj⟩ := eq.symm Z I
  exact ZF.cardinal_not_le_member_l I Z (lab.2 i r ir).1.1 xr
    (ZF.exists_compositionInjection Z I inj bj.1)

theoremₛ restrictLabels (lab : Labels I w κ X a)
    (cut : Below I X a μ D) (acc : Accumulates I a μ) (res : M.IsRestrictionOf I b a D) :
    Labels I w μ D b ∧ Unbounded I μ b := by
  have fn := res.isSetFunctionFromTo lab.1 (fun i m => ((cut i).mp m).1)
  refine ⟨⟨⟨fn.1, fn.2.1, ?_⟩, fun i r ir => lab.2 i r ((res.2 i r).mp ir).2⟩, ?_⟩
  · intro i id
    obtain_dep ⟨r, _, ir⟩ := fn.2.2 i id
    exact ⟨r, membersBelow C lab cut id ((res.2 i r).mp ir).2, ir⟩
  intro ξ xm
  obtain_dep ⟨i, r, ir, xr, rm⟩ := acc.2.2 ξ xm
  have id := (cut i).mpr ⟨lab.1.input_mem_of_pairMember ir, r, ir, rm⟩
  exact ⟨i, r, (res.2 i r).mpr ⟨id, ir⟩, xr⟩

theoremₛ singular (lab : Labels I w κ X a) (prog : Progressive I X a)
    (acc : Accumulates I a μ) (cut : Below I X a μ D)
    (low : Labels I w μ D b) (unb : Unbounded I μ b) :
    M.IsSingularCardinal I μ ∧ Smaller I D μ := by
  obtain_dep ⟨z, zm⟩ := acc.2.1
  obtain_dep ⟨i, r, ir, _, rm⟩ := acc.2.2 z zm
  obtain_dep ⟨ξ, xr, ⟨_, xξ⟩⟩ := prog i r ir
  obtainₛ _, dx := ⟪D ↪ X⟫ using I via (fun i m => ((cut i).mp m).1)
  have sz := ZF.exists_compositionInjection Z I dx xξ
  have xm := acc.1.transitive r rm ξ xr
  obtain_dep ⟨δ, cf⟩ := ZF.cofinality_exists_l I Z (limitOrdinal C acc)
  have card := limitCardinal C lab acc
  refine ⟨⟨card, δ, ?_, cf⟩, ξ, xm, sz⟩
  obtainₛ A, ran := ⟪ranₛ(b)⟫ via Z, low.1
  have sub : M.MemberSubset A μ :=
    fun y m => ((ran y).mp m).elim fun _ iy => low.1.output_mem_of_pairMember iy
  have co : M.IsCofinalSubset A μ := by
    refine ⟨limitOrdinal C acc, sub, fun x => ⟨?_, ?_⟩⟩
    · intro m
      obtain_dep ⟨j, y, jy, xy⟩ := unb x m
      exact ⟨y, (ran y).mpr ⟨j, jy⟩, xy⟩
    rintro ⟨y, m, xy⟩
    exact acc.1.transitive y (sub y m) x xy
  obtain_dep ⟨g, seq, inside⟩ := ZF.cofinal_subset_sequence_l I Z cf co
  have inj := seq.isSetInjectionFromTo Z I
  have into : M.IsSetInjectionFromTo I g δ A := by
    refine ⟨⟨inj.1.1, inj.1.2.1, ?_⟩, inj.2⟩
    intro j jd
    obtain_dep ⟨x, _, jx⟩ := inj.1.2.2 j jd
    exact ⟨x, inside j x jx, jx⟩
  obtain_dep ⟨_, ax⟩ := ZF.range_size_l I Z (acc.1.mem xm) sz low.1 ran
  have bound := ZF.exists_compositionInjection Z I into ax
  rcases KP.ordinal_trichotomy_l K cf.1.1 acc.1 with eq | dm | md
  · subst δ
    exact (ZF.cardinal_not_le_member_l I Z card xm bound).elim
  · exact dm
  exact (ZF.cardinal_not_le_member_l I Z cf.1 (cf.1.1.transitive μ md ξ xm) bound).elim

end InfinitaryCombinatorics.DoddJensen.Spectrum
