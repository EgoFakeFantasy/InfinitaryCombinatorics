import InfinitaryCombinatorics.InnerModel.Products.Bounds
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoveringSuccessor

/-! # Diagonal upper bounds at a singular cardinal

Index at most μ given sections by ordinals below μ. At coordinate
r > cf μ, bound the part of the cofinal sequence lying in r. Only
sections indexed below that bound contribute. Every section is then
handled on an entire tail. This argument does not use covering.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DiagonalAt / diagonalAt_m (a δ L B e i v) in M using I :=
  ⟪∀ r, Formula.satisfies_orderedPairMem_iff(i,r,a) → v ∈ r ∧
    (δ ∈ r → ∀ f ∈ B, ∀ j x, Formula.satisfies_orderedPairMem_iff(f,j,e) →
      Formula.satisfies_orderedPairMem_iff(i,x,f) → ∀ y ∈ L, j ∈ y → y ∈ r → x ∈ v)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w μ δ X a F L B e i r : M.Domain}

theoremₛ diagonalCoordinate (hw : M.IsOmega w) (lab : Labels I w μ X a)
    (space : Space I μ X a F) (small : M.CardinalLessOrEqual I L δ)
    (sub : M.MemberSubset B F) (inj : M.IsSetInjectionFromTo I e B μ)
    (ir : M.PairMember I i r a) :
    ∃ v, M.mem v r ∧ DiagonalAt I a δ L B e i v := by
  by_cases dr : M.mem δ r
  · have reg := (lab.2 i r ir).2
    obtain_dep ⟨c, cr, cut⟩ := boundInside C reg dr small
    obtain_dep ⟨U, ub, size, early⟩ := dj_piece_l Z inj c
    obtain_dep ⟨v, vr, high⟩ := sectionUpper C reg cr space
      (lab.1.input_mem_of_pairMember ir) ir (fun f m => sub f (ub f m)) size
    refine ⟨v, vr, ?_⟩
    intro r' ir'
    obtain rfl := lab.1.1.2 i r r' ir ir'
    refine ⟨vr, ?_⟩
    intro _ f _ j x fj ix y yl jy yr
    exact high f (early f j fj ((reg.1.1.mem cr).transitive y (cut y yl yr) j jy)) x ix
  obtain_dep ⟨v, vr⟩ := nonemptyCoordinate C hw lab ir
  refine ⟨v, vr, ?_⟩
  intro r' ir'
  obtain rfl := lab.1.1.2 i r r' ir ir'
  exact ⟨vr, fun h => (dr h).elim⟩

theoremₛ diagonalUpper (hw : M.IsOmega w) (cf : M.IsCofinality I δ μ)
    (dm : M.mem δ μ) (lab : Labels I w μ X a) (space : Space I μ X a F) :
    Directed I μ a F := by
  obtain_dep ⟨q, seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨L, ran, un⟩ := seq.isLimit.2.2
  have small := ZF.range_size_l I Z cf.1.1
    (ZF.exists_inclusionInjection Z I (source := δ) (fun _ h => h)) seq.isSetFunctionFromTo ran
  rintro B sub ⟨e, inj⟩
  let φ : BinarySchema 5 := ⟨closedₛ diagonalAt_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨Fin.cases a (Fin.cases δ (Fin.cases L (Fin.cases B (fun _ => e)))), fun _ => a⟩
  have read i v : φ.denote ρ i v ↔ DiagonalAt I a δ L B e i v := readₛ diagonalAt_sat_l I ..
  have ord := seq.isLimitOrdinal.1
  obtain_dep ⟨g, gn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := X) (Y := μ) (by
    intro i ix
    obtain_dep ⟨r, rm, ir⟩ := lab.1.2.2 i ix
    obtain_dep ⟨v, vr, high⟩ := diagonalCoordinate C hw lab space small sub inj ir
    exact ⟨v, ord.transitive r rm v vr, (read i v).mpr high⟩)
  have bound i v (e : M.PairMember I i v g) := (read i v).mp (pick i v e)
  refine ⟨g, (space g).mpr ⟨gn, fun i r v ir iv => (bound i v iv r ir).1⟩, ?_⟩
  intro f fb
  obtain_dep ⟨j, jm, fj⟩ := inj.1.2.2 f fb
  obtain_dep ⟨y, yl, jy⟩ := (un j).mp jm
  obtain_dep ⟨_, h⟩ := (ran y).mp yl
  have ym := seq.isSetFunctionFromTo.output_mem_of_pairMember h
  have both : ∃ ξ, M.mem ξ μ ∧ M.mem δ ξ ∧ M.mem y ξ := by
    rcases ord.compare_eq_l Z.1 dm ym with rfl | dy | yd
    · obtain_dep ⟨ξ, xm, dx⟩ := seq.isLimitOrdinal.2.2 δ dm
      exact ⟨ξ, xm, dx, dx⟩
    · obtain_dep ⟨ξ, xm, yx⟩ := seq.isLimitOrdinal.2.2 y ym
      exact ⟨ξ, xm, (ord.mem xm).transitive y yx δ dy, yx⟩
    obtain_dep ⟨ξ, xm, dx⟩ := seq.isLimitOrdinal.2.2 δ dm
    exact ⟨ξ, xm, dx, (ord.mem xm).transitive δ dx y yd⟩
  obtain_dep ⟨ξ, xm, dx, yx⟩ := both
  refine ⟨ξ, xm, ?_⟩
  intro i r x v ir xr ix iv
  have tr := (lab.2 i r ir).2.1.1.transitive ξ xr
  exact (bound i v iv r ir).2 (tr δ dx) f fb j x fj ix y yl jy (tr y yx)

end InfinitaryCombinatorics.DoddJensen.Products
