import InfinitaryCombinatorics.InnerModel.Products.RegularFactors
import InfinitaryCombinatorics.InnerModel.Products.Uniqueness
import InfinitaryCombinatorics.InnerModel.Products.TailFilter
import InfinitaryCombinatorics.InnerModel.Products.Sentence

/-! # Internal representations of pseudopowers

The filter need only be proper and see every label tail. For a strictly
increasing cofinal enumeration this is equivalent to seeing all order
tails. The size bound ρ is an independent parameter below μ.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Rep / rep_m (w μ ρ τ) in M using I :=
  ⟪Formula.satisfies_isInfiniteCardinal_iff(w,τ) ∧ Formula.satisfies_isCofinality_iff(τ,τ) ∧
    ∃ X a U F, X ⊆ μ ∧ Formula.satisfies_cardinalLessOrEqual_iff(X,ρ) ∧
      Labels(w,μ,X,a) ∧ Sorted(a) ∧ Unbounded(μ,a) ∧ Progressive(X,a) ∧
      IsFilter_d(X,U) ∧ Proper_d(U) ∧ Sees(μ,a,U) ∧ Space(μ,X,a,F) ∧ ViaScale(U,F,τ)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w μ δ θ ρ τ X a : M.Domain}

theoremₛ cofinalityBound (cf : M.IsCofinality I δ μ) (cr : M.IsOrdinal ρ)
    (lab : Labels I w μ X a) (unb : Unbounded I μ a)
    (size : M.CardinalLessOrEqual I X ρ) : M.MemberSubset δ ρ := by
  rcases KP.ordinal_trichotomy_l K cf.1.1 cr with eq | dr | rd
  · exact eq ▸ fun _ h => h
  · exact cr.transitive δ dr
  obtainₛ R, ran := ⟪ranₛ(a)⟫ via Z, lab.1
  have sub : M.MemberSubset R μ := fun r m =>
    ((ran r).mp m).elim fun _ ir => lab.1.output_mem_of_pairMember ir
  obtain_dep ⟨b, bm, bound⟩ := (ZF.small_subset_bounded_l I Z cf sub rd
    (ZF.range_size_l I Z cr size lab.1 ran)).exists_bound
  obtain_dep ⟨i, r, ir, br⟩ := unb b bm
  rcases bound r ((ran r).mpr ⟨i, ir⟩) with eq | rb
  · subst r
    exact (KP.mem_irrefl_d K b br).elim
  exact (KP.mem_irrefl_d K r ((lab.2 i r ir).1.1.1.transitive b br r rb)).elim

theoremₛ rep_iff (law : TailLaw I) (hw : M.IsOmega w) (cm : M.IsCardinal I μ)
    (cf : M.IsCofinality I δ μ) (dm : M.mem δ μ) (next : M.IsHartogsNumber I θ μ)
    (cr : M.IsCardinal I ρ) (rm : M.mem ρ μ) :
    Rep I w μ ρ τ ↔ M.MemberSubset δ ρ ∧ τ = θ := by
  have wm := dj_singular_uncountable_l Z hw (μ := μ) ⟨cm, δ, dm, cf⟩
  have inf : M.IsInfiniteCardinal I w μ :=
    ⟨cm, ZF.exists_inclusionInjection Z I (cm.1.transitive w wm)⟩
  have reg := ZFC.hartogs_regular_l I C hw inf next
  have value X a (size : M.CardinalLessOrEqual I X ρ) (lab : Labels I w μ X a)
      (co : Unbounded I μ a) := law w μ δ θ X a hw cm cf dm next ⟨ρ, rm, size⟩ lab co
  constructor
  · rintro ⟨_, rt, Y, b, U, F, _, size, lab, _, co, _, fil, proper, sees, space, scale⟩
    obtain_dep ⟨G, sp, _, sc⟩ := value Y b size lab co
    have eq := Z.1.eq_of_same_members F G fun f => (space f).trans (sp f).symm
    subst G
    exact ⟨cofinalityBound C cf cr.1 lab co size,
      unique C cm.1 space fil proper rt reg scale (transfer C sees sc)⟩
  rintro ⟨dr, rfl⟩
  obtain_dep ⟨Y, b, sub, ⟨_, yd⟩, lab, sorted, co, prog⟩ := sortedFactors C hw cm cf dm
  obtainₛ _, inc := ⟪δ ↪ ρ⟫ using I via dr
  have size := ZF.exists_compositionInjection Z I yd inc
  obtain_dep ⟨_, seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨U, fil, proper, sees⟩ := labelFilter C seq.isLimitOrdinal lab co
  obtain_dep ⟨F, sp, _, sc⟩ := value Y b size lab co
  have mt := (next.2 μ cm.1).mpr
    (ZF.exists_inclusionInjection Z I (source := μ) (fun _ h => h))
  exact ⟨⟨reg.1, ZF.exists_inclusionInjection Z I
    (next.1.transitive w (next.1.transitive μ mt w wm))⟩, reg, Y, b, U, F,
    sub, size, lab, sorted, co, prog, fil, proper, sees, sp, transfer C sees sc⟩

end InfinitaryCombinatorics.DoddJensen.Products
