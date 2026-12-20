import InfinitaryCombinatorics.InnerModel.Tables.InitialOmega

/-! # The ZFC obstruction when the interval is infinite -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w d c B : M.Domain}

/-- The supremum of the first ω cardinals in the interval is itself a
cardinal in [d,c]. It has cofinality at most ω. -/
theoremₛ jumpCardinal (hw : M.IsOmega w) (cc : M.IsCardinal I c) (wd : M.mem w d)
    (intv : Interval I d c B) (infinite : ¬ Finite_d I w B) :
    ∃ κ δ, M.IsCardinal I κ ∧ M.MemberSubset d κ ∧ M.MemberSubset κ c ∧
      M.IsCofinality I δ κ ∧ M.MemberSubset δ w := by
  obtain_dep ⟨g, gn, sorted⟩ := firstOmega C hw cc.1 (fun r h => ((intv r).mp h).1) infinite
  obtainₛ L, ran := ⟪ranₛ(g)⟫ via Z, gn
  obtainₛ k, un := ⟪⋃L⟫ via Z
  have facts r (rl : M.mem r L) := (intv r).mp
    (((ran r).mp rl).elim fun _ p => gn.output_mem_of_pairMember p)
  have next r (rl : M.mem r L) : ∃ s, M.mem s L ∧ M.mem r s := by
    obtain_dep ⟨i, ir⟩ := (ran r).mp rl
    obtain_dep ⟨j, ij, jw⟩ := hw.1.2 i (gn.input_mem_of_pairMember ir)
    obtain_dep ⟨s, _, js⟩ := gn.2.2 j jw
    exact ⟨s, (ran s).mpr ⟨j, js⟩, sorted i j r s ij.predecessor_mem ir js⟩
  have lk : M.MemberSubset L k := fun r m => (un r).mpr (next r m)
  have kc : M.MemberSubset k c := by
    intro x xk
    obtain_dep ⟨r, rl, xr⟩ := (un x).mp xk
    exact cc.1.transitive r (facts r rl).1 x xr
  have ord := cc.1.of_transitive_subset kc (by
    intro x xk y yx
    obtain_dep ⟨r, rl, xr⟩ := (un x).mp xk
    exact (un y).mpr ⟨r, rl, (facts r rl).2.1.1.transitive x xr y yx⟩)
  obtain_dep ⟨z, _, zw⟩ := hw.1.1
  obtain_dep ⟨a, ab, za⟩ := gn.2.2 z zw
  have dk : M.MemberSubset d k := fun x xd =>
    (un x).mpr ⟨a, (ran a).mpr ⟨z, za⟩, ((intv a).mp ab).2.2 x xd⟩
  have ck : M.IsCardinal I k := by
    refine ⟨ord, ?_⟩
    intro x xk eq
    obtain_dep ⟨r, rl, xr⟩ := (un x).mp xk
    obtainₛ _, inc := ⟪r ↪ k⟫ using I via (ord.transitive r (lk r rl))
    obtain_dep ⟨_, small⟩ := eq.symm Z I
    exact ZF.cardinal_not_le_member_l I Z (facts r rl).2.1 xr
      (ZF.exists_compositionInjection Z I inc small.1)
  have lim : M.IsLimitOrdinal k := by
    refine ⟨ord, ⟨w, dk w wd⟩, ?_⟩
    intro x xk
    obtain_dep ⟨r, rl, xr⟩ := (un x).mp xk
    exact ⟨r, lk r rl, xr⟩
  obtain_dep ⟨δ, cf⟩ := ZF.cofinality_exists_l I Z lim
  refine ⟨k, δ, ck, dk, kc, cf, ?_⟩
  rcases KP.ordinal_trichotomy_l K cf.1.1 (hw.isOrdinal K) with eq | dw | wδ
  · exact eq ▸ fun _ m => m
  · exact (hw.isOrdinal K).transitive δ dw
  have size := ZF.range_size_l I Z (hw.isOrdinal K)
    (ZF.exists_inclusionInjection Z I (source := w) (fun _ m => m)) gn ran
  obtain_dep ⟨b, bk, bound⟩ := (ZF.small_subset_bounded_l I Z cf lk wδ size).exists_bound
  obtain_dep ⟨r, rl, br⟩ := (un b).mp bk
  rcases bound r rl with eq | rb
  · subst r
    exact (KP.mem_irrefl_d K b br).elim
  exact (KP.mem_irrefl_d K r ((facts r rl).2.1.1.transitive b br r rb)).elim

end InfinitaryCombinatorics.DoddJensen.Tables
