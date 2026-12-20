import InfinitaryCombinatorics.InnerModel.Products.TailFilter
import InfinitaryCombinatorics.InnerModel.Products.Diagonal

/-! # Completeness of label-tail filters

A filter is closed below σ when every family of fewer than σ of its
members has a common refinement in the filter. This includes the
empty family and uses no regularity assumption on σ.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Meets / meets_m (σ U) in M using I :=
  ⟪∀ T R, Smaller(T,σ) → Formula.satisfies_isFunctionFromTo_iff(R,T,U) →
    ∃ Y ∈ U, ∀ t B, Formula.satisfies_orderedPairMem_iff(t,B,R) → Y ⊆ B⟫

set_predicate CutAt / cutAt_m (D a R t ξ) in M using I :=
  ⟪∀ B, Formula.satisfies_orderedPairMem_iff(t,B,R) → ContainsTail(D,a,B,ξ)⟫

set_predicate Beyond / beyond_m (a ξ Y) in M using I :=
  ⟪∀ i ∈ Y, ∃ r, Formula.satisfies_orderedPairMem_iff(i,r,a) ∧ ξ ∈ r⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ μ δ σ X a U D : M.Domain}

/-- Bound the cutoffs of all the input sets by a single ordinal below μ. -/
theoremₛ tail_meets (lab : Labels I w κ X a)
    (cf : M.IsCofinality I δ μ) (le : M.MemberSubset σ δ)
    (mem : ∀ Y, M.mem Y U ↔ M.MemberSubset Y X ∧ ∃ ξ, M.mem ξ μ ∧ ContainsTail I D a Y ξ) :
    Meets I σ U := by
  rintro T R ⟨d, ds, size⟩ fn
  let φ : BinarySchema 3 := ⟨closedₛ cutAt_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases D (Fin.cases a (fun _ => R)), fun _ => R⟩
  have read t ξ : φ.denote ρ t ξ ↔ CutAt I D a R t ξ := readₛ cutAt_sat_l I ..
  obtain_dep ⟨g, gn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := T) (Y := μ) (by
    intro t tt
    obtain_dep ⟨B, bu, tb⟩ := fn.2.2 t tt
    obtain_dep ⟨_, ξ, xm, high⟩ := (mem B).mp bu
    refine ⟨ξ, xm, (read t ξ).mpr ?_⟩
    intro B' tb'
    obtain rfl := fn.1.2 t B B' tb tb'
    exact high)
  obtainₛ L, ran := ⟪ranₛ(g)⟫ via Z, gn
  have sub : M.MemberSubset L μ := fun x m =>
    ((ran x).mp m).elim fun _ e => gn.output_mem_of_pairMember e
  have lo := le d ds
  obtain_dep ⟨b, bm, bound⟩ := (ZF.small_subset_bounded_l I Z cf sub lo
    (ZF.range_size_l I Z (cf.1.1.mem lo) size gn ran)).exists_bound
  obtainₛ Y, sep := ⟪i ∈ X | i ∈ D ∧ ∃ r, Formula.satisfies_orderedPairMem_iff(i,r,a) ∧ b ∈ r⟫
    via Z using I
  refine ⟨Y, (mem Y).mpr ⟨fun i m => ((sep i).mp m).1, b, bm, ?_⟩, ?_⟩
  · exact fun i r ir id br => (sep i).mpr ⟨lab.1.input_mem_of_pairMember ir, id, r, ir, br⟩
  intro t B tb i iy
  obtain_dep ⟨_, id, r, ir, br⟩ := (sep i).mp iy
  obtain_dep ⟨ξ, _, tx⟩ := gn.2.2 t (fn.input_mem_of_pairMember tb)
  refine (read t ξ).mp (pick t ξ tx) B tb i r ir id ?_
  rcases bound ξ ((ran ξ).mpr ⟨t, tx⟩) with eq | xb
  · exact eq.symm ▸ br
  exact (lab.2 i r ir).1.1.1.transitive b br ξ xb

/-- For a cofinality shorter than σ the filter would contain a set
on which labels are both below μ and above every ordinal below μ. -/
theoremₛ meets_bound (lab : Labels I w κ X a)
    (cf : M.IsCofinality I δ μ) (cs : M.IsCardinal I σ)
    (fil : IsFilter_d X U) (proper : Proper_d U) (closed : Meets I σ U)
    (sees : Sees I μ a U) (du : M.mem D U)
    (low : ∀ i, M.mem i D → ∀ r, M.PairMember I i r a → M.mem r μ) :
    M.MemberSubset σ δ := by
  rcases KP.ordinal_trichotomy_l K cs.1 cf.1.1 with eq | sd | ds
  · exact eq ▸ fun _ m => m
  · exact cf.1.1.transitive σ sd
  obtain_dep ⟨q, seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨L, ran, un⟩ := seq.isLimit.2.2
  have size := ZF.range_size_l I Z cf.1.1
    (ZF.exists_inclusionInjection Z I (source := δ) (fun _ h => h)) seq.isSetFunctionFromTo ran
  let φ : BinarySchema 1 := ⟨closedₛ beyond_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => a, fun _ => a⟩
  have read ξ Y : φ.denote ρ ξ Y ↔ Beyond I a ξ Y := readₛ beyond_sat_l I ..
  obtain_dep ⟨g, gn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := L) (Y := U) (by
    intro ξ xl
    obtain_dep ⟨_, e⟩ := (ran ξ).mp xl
    obtain_dep ⟨Y, yu, high⟩ := sees ξ (seq.isSetFunctionFromTo.output_mem_of_pairMember e)
    exact ⟨Y, yu, (read ξ Y).mpr high⟩)
  obtain_dep ⟨Y, yu, meet⟩ := closed L g ⟨δ, ds, size⟩ gn
  obtain_dep ⟨P, pu, pd, py⟩ := fil.2.2.2 D Y du yu
  obtain_dep ⟨i, ip⟩ := proper P pu
  obtain_dep ⟨r, _, ir⟩ := lab.1.2.2 i (fil.1 P pu i ip)
  obtain_dep ⟨ξ, xl, rx⟩ := (un r).mp (low i (pd i ip) r ir)
  obtain_dep ⟨B, _, xb⟩ := gn.2.2 ξ xl
  obtain_dep ⟨s, is', xs⟩ := (read ξ B).mp (pick ξ B xb) i (meet ξ B xb i (py i ip))
  obtain rfl := lab.1.1.2 i r s ir is'
  exact (KP.mem_irrefl_d K r ((lab.2 i r ir).1.1.1.transitive ξ xs r rx)).elim

end InfinitaryCombinatorics.DoddJensen.Spectrum
