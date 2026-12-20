import InfinitaryCombinatorics.InnerModel.Products.Rows
import InfinitaryCombinatorics.InnerModel.BlockAssembly

/-! # Bounding at a regular coordinate

Only the values lying in the current regular factor need to be
bounded. We use this observation both for a block of ordinals and
for the cutoffs in the diagonal upper bound.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate LiftAt / liftAt_m (a Y d i v) in M using I :=
  ⟪∀ r, Formula.satisfies_orderedPairMem_iff(i,r,a) →
    v ∈ r ∧ (d ∈ r → ∀ x ∈ Y, x ∈ r → x ∈ v)⟫

set_predicate Covers / covers_m (μ a F Y g) in M using I :=
  ⟪g ∈ F ∧ ∀ f ∈ F, (∀ i x, Formula.satisfies_orderedPairMem_iff(i,x,f) → x ∈ Y) →
    TailLt(μ,a,f,g)⟫

set_predicate Cofinal / cofinal_m (μ a F H) in M using I :=
  ⟪H ⊆ F ∧ ∀ f ∈ F, ∃ g ∈ H, TailLt(μ,a,f,g)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w μ X a F Y d i r U : M.Domain}

theoremₛ boundInside (reg : M.IsCofinality I r r) (dr : M.mem d r)
    (size : M.CardinalLessOrEqual I Y d) :
    ∃ v, M.mem v r ∧ ∀ x, M.mem x Y → M.mem x r → M.mem x v := by
  obtainₛ B, sep := ⟪x ∈ Y | x ∈ r⟫ via Z
  obtainₛ _, inc := ⟪B ↪ Y⟫ using I via (fun x m => ((sep x).mp m).1)
  obtain_dep ⟨_, g⟩ := size
  obtain_dep ⟨b, br, upper⟩ := (ZF.small_subset_bounded_l I Z reg
    (fun x m => ((sep x).mp m).2) dr (ZF.exists_compositionInjection Z I inc g)).exists_bound
  obtain_dep ⟨_, seq⟩ := reg.hasCofinalSequence
  obtain_dep ⟨v, vr, bv⟩ := seq.isLimitOrdinal.2.2 b br
  refine ⟨v, vr, ?_⟩
  intro x xy xr
  rcases upper x ((sep x).mpr ⟨xy, xr⟩) with eq | xb
  · exact eq.symm ▸ bv
  exact (reg.1.1.mem vr).transitive b bv x xb

theoremₛ sectionUpper (reg : M.IsCofinality I r r) (dr : M.mem d r)
    (space : Space I μ X a F) (ix : M.mem i X) (ir : M.PairMember I i r a)
    (sub : M.MemberSubset U F) (size : M.CardinalLessOrEqual I U d) :
    ∃ v, M.mem v r ∧ ∀ f, M.mem f U → ∀ x, M.PairMember I i x f → M.mem x v := by
  have row f (m : M.mem f U) := (space f).mp (sub f m)
  have hz : M.Models ZF := Z
  obtainₛ (point) g, fn, graph := ⟪f ∈ U ↦ x ∈ r | ⟨i,x⟩[_] ∈ f⟫ using I
  case value =>
    intro f m
    obtain_dep ⟨x, _, e⟩ := (row f m).1.2.2 i ix
    exact ⟨x, (row f m).2 i r x ir e, e, fun y iy => (row f m).1.1.2 i x y e iy⟩
  obtainₛ R, ran := ⟪ranₛ(g)⟫ via Z, fn
  obtain_dep ⟨v, vr, up⟩ := boundInside C reg dr
    (ZF.range_size_l I Z (reg.1.1.mem dr) size fn ran)
  exact ⟨v, vr, fun f m x e => up x ((ran x).mpr ⟨f, (graph f x).mpr ⟨m, e⟩⟩)
    ((row f m).2 i r x ir e)⟩

theoremₛ liftBlock (hw : M.IsOmega w) (ord : M.IsOrdinal μ) (lab : Labels I w μ X a)
    (space : Space I μ X a F) (small : Smaller I Y μ) :
    ∃ g, Covers I μ a F Y g := by
  obtain_dep ⟨d, dm, size⟩ := small
  let φ : BinarySchema 3 := ⟨closedₛ liftAt_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases a (Fin.cases Y (fun _ => d)), fun _ => a⟩
  have read i v : φ.denote ρ i v ↔ LiftAt I a Y d i v := readₛ liftAt_sat_l I ..
  obtain_dep ⟨g, fn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := X) (Y := μ) (by
    intro i ix
    obtain_dep ⟨r, rm, ir⟩ := lab.1.2.2 i ix
    have haveBound : ∃ v, M.mem v r ∧ (M.mem d r → ∀ x, M.mem x Y → M.mem x r → M.mem x v) := by
      by_cases dr : M.mem d r
      · obtain_dep ⟨v, vr, h⟩ := boundInside C (lab.2 i r ir).2 dr size
        exact ⟨v, vr, fun _ => h⟩
      obtain_dep ⟨v, vr⟩ := nonemptyCoordinate C hw lab ir
      exact ⟨v, vr, fun h => (dr h).elim⟩
    obtain_dep ⟨v, vr, vb⟩ := haveBound
    refine ⟨v, ord.transitive r rm v vr, (read i v).mpr ?_⟩
    intro r' ir'
    obtain rfl := lab.1.1.2 i r r' ir ir'
    exact ⟨vr, vb⟩)
  have bound i v (e : M.PairMember I i v g) := (read i v).mp (pick i v e)
  refine ⟨g, (space g).mpr ⟨fn, fun i r v ir iv => (bound i v iv r ir).1⟩, ?_⟩
  intro f m into
  exact ⟨d, dm, fun i r x v ir dr ix iv =>
    (bound i v iv r ir).2 dr x (into i x ix) (((space f).mp m).2 i r x ir ix)⟩

end InfinitaryCombinatorics.DoddJensen.Products
