import InfinitaryCombinatorics.InnerModel.Products.Scale
import YesMetaZFC.SetTheory.CountableChain

/-! # An internal progressive set cofinal in a singular cardinal

Map each entry of a cofinal sequence to a successor cardinal above
both the entry and cf μ. Taking the actual range eliminates repetitions.
The identity graph enumerates it in ordinal order.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Sorted / sorted_m (a) in M using I :=
  ⟪∀ i j r s, i ∈ j → Formula.satisfies_orderedPairMem_iff(i,r,a) →
    Formula.satisfies_orderedPairMem_iff(j,s,a) → r ∈ s⟫

set_predicate Progressive / progressive_m (X a) in M using I :=
  ⟪∀ i r, Formula.satisfies_orderedPairMem_iff(i,r,a) → Smaller(X,r)⟫

set_predicate NextRegular / nextRegular_m (w δ q i r) in M using I :=
  ⟪Formula.satisfies_isInfiniteCardinal_iff(w,r) ∧ Formula.satisfies_isCofinality_iff(r,r) ∧
    δ ∈ r ∧ ∀ x, Formula.satisfies_orderedPairMem_iff(i,x,q) → x ∈ r⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w μ δ x : M.Domain}

theoremₛ aboveRegular (hw : M.IsOmega w) (cm : M.IsCardinal I μ)
    (cf : M.IsCofinality I δ μ) (dm : M.mem δ μ) (xm : M.mem x μ) :
    ∃ r, M.mem r μ ∧ M.IsInfiniteCardinal I w r ∧ M.IsCofinality I r r ∧
      M.mem δ r ∧ M.mem x r := by
  have wm := dj_singular_uncountable_l Z hw (μ := μ) ⟨cm, δ, dm, cf⟩
  obtain_dep ⟨ν, nm, inf, xn, dn⟩ := ZF.common_cardinal_l I Z cm.1 wm xm dm
  obtain_dep ⟨r, next⟩ := ZF.exists_hartogsNumber Z I ν
  have reg := ZFC.hartogs_regular_l I C hw inf next
  have rm : M.mem r μ := by
    rcases KP.ordinal_trichotomy_l K next.1 cm.1 with eq | h | mr
    · subst r
      rcases reg.2.2 δ cf.2.1 with e | md
      · exact (KP.mem_irrefl_d K μ (e.symm ▸ dm)).elim
      exact (KP.mem_irrefl_d K μ (cm.1.transitive δ dm μ md)).elim
    · exact h
    exact (ZF.cardinal_not_le_member_l I Z cm nm ((next.2 μ cm.1).mp mr)).elim
  have nr := (next.2 ν inf.1.1).mpr
    (ZF.exists_inclusionInjection Z I (source := ν) (fun _ m => m))
  obtain_dep ⟨_, wn⟩ := inf.2
  obtainₛ _, inc := ⟪ν ↪ r⟫ using I via (next.1.transitive ν nr)
  exact ⟨r, rm, ⟨reg.1, ZF.exists_compositionInjection Z I wn inc⟩, reg,
    (next.2 δ cf.1.1).mpr dn, (next.2 x (cm.1.mem xm)).mpr xn⟩

theoremₛ sortedFactors (hw : M.IsOmega w) (cm : M.IsCardinal I μ)
    (cf : M.IsCofinality I δ μ) (dm : M.mem δ μ) :
    ∃ X a, M.MemberSubset X μ ∧ M.CardinalLessOrEqual I X δ ∧ Labels I w μ X a ∧
      Sorted I a ∧ Unbounded I μ a ∧ Progressive I X a := by
  obtain_dep ⟨q, seq⟩ := cf.hasCofinalSequence
  have qn := seq.isSetFunctionFromTo
  let φ : BinarySchema 3 :=
    ⟨closedₛ nextRegular_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases w (Fin.cases δ (fun _ => q)), fun _ => q⟩
  have read i r : φ.denote ρ i r ↔ NextRegular I w δ q i r :=
    readₛ nextRegular_sat_l I Z.1 ..
  obtain_dep ⟨f, fn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := δ) (Y := μ) (by
    intro i id
    obtain_dep ⟨x, xm, ix⟩ := qn.2.2 i id
    obtain_dep ⟨r, rm, inf, reg, dr, xr⟩ := aboveRegular C hw cm cf dm xm
    exact ⟨r, rm, (read i r).mpr ⟨inf, reg, dr, fun y iy => qn.1.2 i x y ix iy ▸ xr⟩⟩)
  obtainₛ X, ran := ⟪ranₛ(f)⟫ via Z, fn
  have sub : M.MemberSubset X μ :=
    fun r rx => ((ran r).mp rx).elim fun _ ir => fn.output_mem_of_pairMember ir
  have size := ZF.range_size_l I Z cf.1.1
    (ZF.exists_inclusionInjection Z I (source := δ) (fun _ m => m)) fn ran
  obtain_dep ⟨a, an, edge⟩ := fn0_identity_l K X
  have info r (rx : M.mem r X) : M.IsInfiniteCardinal I w r ∧
      M.IsCofinality I r r ∧ M.mem δ r := by
    obtain_dep ⟨i, ir⟩ := (ran r).mp rx
    have row := (read i r).mp (pick i r ir)
    exact ⟨row.1, row.2.1, row.2.2.1⟩
  refine ⟨X, a, sub, size, ⟨(fn0_function_l K an).mono_target_l I sub, ?_⟩, ?_, ?_, ?_⟩
  · intro i r ir
    obtain_dep ⟨ix, rfl⟩ := (edge i r).mp ir
    exact ⟨(info i ix).1, (info i ix).2.1⟩
  · intro i j r s ij ir js
    obtain rfl := ((edge i r).mp ir).2
    obtain rfl := ((edge j s).mp js).2
    exact ij
  · intro ξ xm
    obtain_dep ⟨L, range, un⟩ := seq.isLimit.2.2
    obtain_dep ⟨x, xl, xx⟩ := (un ξ).mp xm
    obtain_dep ⟨i, ix⟩ := (range x).mp xl
    obtain_dep ⟨r, rm, ir⟩ := fn.2.2 i (qn.input_mem_of_pairMember ix)
    have xr := ((read i r).mp (pick i r ir)).2.2.2 x ix
    exact ⟨r, r, (edge r r).mpr ⟨(ran r).mpr ⟨i, ir⟩, rfl⟩,
      (cm.1.mem rm).transitive x xr ξ xx⟩
  intro i r ir
  obtain_dep ⟨ix, rfl⟩ := (edge i r).mp ir
  exact ⟨δ, (info i ix).2.2, size⟩

end InfinitaryCombinatorics.DoddJensen.Products
