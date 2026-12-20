import InfinitaryCombinatorics.InnerModel.StarTests
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # Numbered supports and fresh indices

Choose one enumeration for each support, padding by a fixed index.
To avoid a recursion through κ, give each (list, function, finite cut)
a disjoint fibre of size κ. The range of the corresponding list misses
some index in that fibre. This works also at singular κ.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.Ideal

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Reserved / reserved_m (J p h m i) in M using I :=
  ⟪∃ a b c r, OrderedPairConvention.Interpretation.satisfies_code_iff(a,p,h) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(b,a,m) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(c,b,r) ∧
    Formula.satisfies_orderedPairMem_iff(c,i,J)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ s P H J p h i m : M.Domain}

theoremₛ numberBlocks {z t} (wk : M.MemberSubset w κ) (zk : M.mem z κ)
    (ot : M.IsOrdinal t) (cov : Blocks I κ w t) :
    ∃ P, M.CardinalLessOrEqual I P t ∧ SupportBase I w κ s P := by
  obtain_dep ⟨A, size, small, covers⟩ := cov
  let φ : BinarySchema 2 := ⟨closedₛ supportList_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases w (fun _ => κ), fun _ => w⟩
  have read Y f : φ.denote ρ Y f ↔ SupportList I w κ Y f := readₛ supportList_sat_l I Z.1 ..
  obtain_dep ⟨_, F, fn, graph⟩ := ZFC.collect_choice_l I C φ ρ A (by
    intro Y ya
    obtain_dep ⟨sub, j, inj⟩ := small Y ya
    obtain_dep ⟨f, ff, back⟩ := ZF.injection_retract_l I Z inj sub zk
    refine ⟨f, (read Y f).mpr ⟨ff, ?_⟩⟩
    intro x xy
    obtain_dep ⟨n, nw, xn⟩ := inj.1.2.2 x xy
    exact ⟨n, nw, back x n xn⟩)
  obtainₛ B, ran := ⟪ranₛ(F)⟫ via Z, fn
  have all Y f (e : M.PairMember I Y f F) := (read Y f).mp (graph Y f e)
  have numbered Y (sub : M.MemberSubset Y κ) (sm : M.CardinalLessOrEqual I Y w) :
      ∃ p, M.mem p B ∧ SupportList I w κ Y p := by
    obtain_dep ⟨U, ua, inc⟩ := covers Y sub sm
    obtain_dep ⟨p, _, up⟩ := fn.2.2 U ua
    exact ⟨p, (ran p).mpr ⟨U, up⟩, (all U p up).1,
      fun i m => (all U p up).2 i (inc i m)⟩
  obtain_dep ⟨p, pb, _⟩ := numbered w wk
    (ZF.exists_inclusionInjection Z I (fun _ h => h))
  exact ⟨B, ZF.range_size_l I Z ot size fn ran, ⟨p, pb, fun h => h⟩,
    fun q m => ((ran q).mp m).elim fun Y e => (all Y q e).1, fun _ => numbered⟩

theoremₛ numberedSupports (ck : M.IsUncountableCardinal I w κ)
    (cov : ¬ M.mem s w → Blocks I κ w κ) :
    ∃ P, M.CardinalLessOrEqual I P κ ∧ SupportBase I w κ s P := by
  by_cases strong : M.mem s w
  · obtain_dep ⟨p, fn, _⟩ := ZF.exists_constantFunction Z I (source := w) ck.2
    obtainₛ B, one := ⟪{p}⟫ via Z
    exact ⟨B, singletonBound C one ck.2, ⟨p, (one p).mpr rfl, fun h => h⟩,
      fun q m => ((one q).mp m).symm ▸ fn, fun hs => (hs strong).elim⟩
  exact numberBlocks C (ck.1.1.transitive w ck.2) ck.2 ck.1.1 (cov strong)

theoremₛ reserved_unique {Y q g n}
    (inj : M.IsSetInjectionFromTo I J Y κ) (a : Reserved I J p h m i)
    (b : Reserved I J q g n i) : p = q ∧ h = g ∧ m = n := by
  obtain_dep ⟨a₁, b₁, c₁, _, x₁, y₁, z₁, e₁⟩ := a
  obtain_dep ⟨a₂, b₂, c₂, _, x₂, y₂, z₂, e₂⟩ := b
  obtain rfl := inj.2 _ _ _ e₁ e₂
  obtain ⟨rfl, _⟩ := I.injective z₁ z₂
  obtain ⟨rfl, rfl⟩ := I.injective y₁ y₂
  obtain ⟨rfl, rfl⟩ := I.injective x₁ x₂
  exact ⟨rfl, rfl, rfl⟩

theoremₛ freshInFibre {B Y q} (hw : M.IsOmega w) (ck : M.IsUncountableCardinal I w κ)
    (prod : M.IsCartesianProduct I Y B κ) (inj : M.IsSetInjectionFromTo I J Y κ)
    (qb : M.mem q B) (pf : M.IsSetFunctionFromTo I p w κ) :
    ∃ i c r, M.mem i κ ∧ I.Codes c q r ∧ M.PairMember I c i J ∧
      ∀ k, ¬ M.PairMember I k i p := by
  let φ := BinarySchema.orderedPairWithLeft kpair_convention_l
  let ρ : Env M 1 := ⟨fun _ => q, fun _ => q⟩
  have read x z : φ.denote ρ x z ↔ I.Codes z q x :=
    Formula.denote_orderedPairWithLeft_iff I ρ x z
  have hz : M.Models ZF := Z
  obtainₛ (point) f, fn, graph := ⟪x ∈ κ ↦ z ∈ Y | read(x,z)⟫ using I
  case value =>
    intro x xk
    obtain_dep ⟨z, zx⟩ := (I.total q x).imp (fun _ h => h)
    exact ⟨z, (prod z).mpr ⟨q, qb, x, xk, zx⟩, zx, fun _ h => I.unique zx h⟩
  have codes x z (e : M.PairMember I x z f) : I.Codes z q x := ((graph x z).mp e).2
  obtainₛ g, gn, pair := ⟪J ∘ f⟫ via fn, inj.1
  obtainₛ U, ran := ⟪ranₛ(p)⟫ via Z, pf
  have size := ZF.range_size_l I Z (hw.isOrdinal K)
    (ZF.exists_inclusionInjection Z I (source := w) (fun _ h => h)) pf ran
  apply Classical.byContradiction
  intro bad
  have bound : M.IsSetInjectionFromTo I g κ U := by
    refine ⟨⟨gn.1, gn.2.1, ?_⟩, ?_⟩
    · intro x xk
      obtain_dep ⟨z, zy, xz⟩ := fn.2.2 x xk
      obtain_dep ⟨i, ik, zi⟩ := inj.1.2.2 z zy
      have iu : M.mem i U := by
        apply Classical.byContradiction
        intro miss
        exact bad ⟨i, z, x, ik, codes x z xz, zi, fun k e => miss ((ran i).mpr ⟨k, e⟩)⟩
      exact ⟨i, iu, (pair x i).mpr ⟨xk, z, xz, zi⟩⟩
    intro x y z xz yz
    obtain_dep ⟨_, a, xa, az⟩ := (pair x z).mp xz
    obtain_dep ⟨_, b, yb, bz⟩ := (pair y z).mp yz
    obtain rfl := inj.2 _ _ _ az bz
    exact (I.injective (codes x a xa) (codes y a yb)).2
  obtain_dep ⟨_, small⟩ := size
  exact ZF.cardinal_not_le_member_l I Z ck.1 ck.2 (ZF.exists_compositionInjection Z I bound small)

theoremₛ reserveRows (hw : M.IsOmega w) (ck : M.IsUncountableCardinal I w κ)
    (base : SupportBase I w κ s P) (ps : M.CardinalLessOrEqual I P κ)
    (hs : M.CardinalLessOrEqual I H κ) :
    ∃ Y J, M.IsSetInjectionFromTo I J Y κ ∧ ∀ p, M.mem p P → ∀ h, M.mem h H →
      ∀ m, M.mem m w → ∃ i, M.mem i κ ∧ Reserved I J p h m i ∧ ∀ k, ¬ M.PairMember I k i p := by
  have inf : M.IsInfiniteCardinal I w κ :=
    ⟨ck.1, ZF.exists_inclusionInjection Z I (ck.1.1.transitive w ck.2)⟩
  obtainₛ A, ax := ⟪P × H⟫ using I via Z
  obtainₛ B, bx := ⟪A × w⟫ using I via Z
  obtainₛ Y, yx := ⟪B × κ⟫ using I via Z
  have aSize := ZF.infinite_product_l I Z hw inf ps hs ax
  have bSize := ZF.infinite_product_l I Z hw inf aSize inf.2 bx
  obtain_dep ⟨J, inj⟩ := ZF.infinite_product_l I Z hw inf bSize
    (ZF.exists_inclusionInjection Z I (fun _ h => h)) yx
  refine ⟨Y, J, inj, ?_⟩
  intro p pp h hh m mw
  obtain ⟨a, pa⟩ := I.total p h
  obtain ⟨b, ab⟩ := I.total a m
  have bb := (bx b).mpr ⟨a, (ax a).mpr ⟨p, pp, h, hh, pa⟩, m, mw, ab⟩
  obtain_dep ⟨i, c, r, ik, cr, ci, out⟩ := freshInFibre C hw ck yx inj bb (base.2.1 p pp)
  exact ⟨i, ik, ⟨a, b, c, r, pa, ab, cr, ci⟩, out⟩

end InfinitaryCombinatorics.DoddJensen
