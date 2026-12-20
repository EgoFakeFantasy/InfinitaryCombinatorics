import InfinitaryCombinatorics.InnerModel.CoreFamily
import YesMetaZFC.SetTheory.CollectionChoice
import YesMetaZFC.SetTheory.FinitaryHigh

/-! # Assembling and refining covers inside a ZFC model

Collection and choice choose the actual family of covers. To descend
from μ⁺ to μ, cut an injection into μ⁺ at every ordinal. Each cut has
cardinality at most μ. Regularity of μ⁺ puts an entire request inside
one cut, including when μ is countable.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Slice / slice_m (Y F μ a B) in M using I :=
  ⟪B ⊆ Y ∧ Formula.satisfies_cardinalLessOrEqual_iff(B,μ) ∧
    ∀ x i, Formula.satisfies_orderedPairMem_iff(x,i,F) → i ∈ a → x ∈ B⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w μ ν θ κ P Y : M.Domain}

/-- Use an internal family of local domains to cover the whole domain. -/
theoremₛ assembleBlocks (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w θ)
    (size : M.CardinalLessOrEqual I P θ)
    (sub : ∀ Y, M.mem Y P → M.MemberSubset Y κ)
    (localCov : ∀ Y, M.mem Y P → Blocks I Y μ θ)
    (outer : ∀ X, M.MemberSubset X κ → M.CardinalLessOrEqual I X μ →
      ∃ Y, M.mem Y P ∧ M.MemberSubset X Y) :
    Blocks I κ μ θ := by
  let φ : BinarySchema 2 :=
    ⟨closedₛ blockFamily_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases μ (fun _ => θ), fun _ => μ⟩
  have read A B : φ.denote ρ A B ↔ BlockFamily I A μ θ B := readₛ blockFamily_sat_l I Z.1 ..
  obtain_dep ⟨_, f, fn, pick⟩ := ZFC.collect_choice_l I C φ ρ P (by
    intro A m
    obtain_dep ⟨B, cov⟩ := localCov A m
    exact ⟨B, (read A B).mpr cov⟩)
  obtainₛ R, ran := ⟪ranₛ(f)⟫ via Z, fn
  obtainₛ U, un := ⟪⋃R⟫ via Z
  have chosen A B (e : M.PairMember I A B f) := (read A B).mp (pick A B e)
  have count := ZF.range_size_l I Z inf.1.1 size fn ran
  refine ⟨U, ZFC.infinite_union_l I C hw inf count un ?_, ?_, ?_⟩
  · intro B m
    obtain_dep ⟨A, e⟩ := (ran B).mp m
    exact (chosen A B e).1
  · intro D m
    obtain_dep ⟨B, br, db⟩ := (un D).mp m
    obtain_dep ⟨A, e⟩ := (ran B).mp br
    obtain ⟨da, small⟩ := (chosen A B e).2.1 D db
    exact ⟨fun x dx => sub A (fn.input_mem_of_pairMember e) x (da x dx), small⟩
  intro X xk small
  obtain_dep ⟨A, m, xa⟩ := outer X xk small
  obtain_dep ⟨B, _, e⟩ := fn.2.2 A m
  obtain_dep ⟨D, db, xd⟩ := (chosen A B e).2.2 X xa small
  exact ⟨D, (un D).mpr ⟨B, (ran B).mpr ⟨A, e⟩, db⟩, xd⟩

theoremₛ successorSlices (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w μ)
    (next : M.IsHartogsNumber I ν μ) (limit : M.IsOrdinal θ)
    (bound : M.CardinalLessOrEqual I ν θ) (small : M.CardinalLessOrEqual I Y ν) :
    Blocks I Y μ θ := by
  obtain_dep ⟨F, inj⟩ := small
  let φ : BinarySchema 3 :=
    ⟨closedₛ slice_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases Y (Fin.cases F (fun _ => μ)), fun _ => Y⟩
  have read a B : φ.denote ρ a B ↔ Slice I Y F μ a B := readₛ slice_sat_l I Z.1 ..
  obtain_dep ⟨_, f, fn, pick⟩ := ZFC.collect_choice_l I C φ ρ ν (by
    intro a av
    obtain_dep ⟨B, by', ⟨_, ba⟩, all⟩ := dj_piece_l Z inj a
    obtain_dep ⟨_, am⟩ := (next.2 _ (next.1.mem av)).mp av
    exact ⟨B, (read a B).mpr ⟨by', ZF.exists_compositionInjection Z I ba am, all⟩⟩)
  obtainₛ R, ran := ⟪ranₛ(f)⟫ via Z, fn
  refine ⟨R, ZF.range_size_l I Z limit bound fn ran, ?_, ?_⟩
  · intro B m
    obtain_dep ⟨a, e⟩ := (ran B).mp m
    have cut := (read a B).mp (pick a B e)
    exact ⟨cut.1, cut.2.1⟩
  intro X sub size
  obtainₛ g, restrict := ⟪F ↾ X⟫ using I via Z
  have gn := restrict.isSetFunctionFromTo inj.1 sub
  obtainₛ S, image := ⟪ranₛ(g)⟫ via Z, gn
  have sv : M.MemberSubset S ν := fun i m =>
    ((image i).mp m).elim fun _ e => gn.output_mem_of_pairMember e
  have reg := ZFC.hartogs_regular_l I C hw inf next
  have mv := (next.2 _ inf.1.1).mpr
    (ZF.exists_inclusionInjection Z I (source := μ) (fun _ h => h))
  obtain_dep ⟨b, bv, below⟩ := (ZF.small_subset_bounded_l I Z reg sv mv
    (ZF.range_size_l I Z inf.1.1 size gn image)).exists_bound
  obtain_dep ⟨a, av, ba⟩ := reg.isLimitOrdinal.2.2 b bv
  obtain_dep ⟨B, _, e⟩ := fn.2.2 a av
  refine ⟨B, (ran B).mpr ⟨a, e⟩, ?_⟩
  intro x m
  obtain_dep ⟨i, _, xi⟩ := gn.2.2 x m
  apply ((read a B).mp (pick a B e)).2.2 x i ((restrict.2 _ _).mp xi).2
  rcases below i ((image i).mpr ⟨x, xi⟩) with eq | ib
  · exact eq.symm ▸ ba
  exact (next.1.mem av).transitive b ba i ib

end InfinitaryCombinatorics.DoddJensen
