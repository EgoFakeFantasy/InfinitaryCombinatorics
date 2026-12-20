import InfinitaryCombinatorics.InnerModel.Products.ReadComparison
import InfinitaryCombinatorics.InnerModel.Products.Pseudopower

/-! # Reading a single representation

The set of indices is literally a subset of the initial ordinal of μ.
Strict monotonicity converts the two formulations of the tail condition.
The ideal and the represented length are unchanged.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PCF PcfProject
open FilterZF
variable {μ ρ τ : Cardinal.{u}} {S : Set (Point μ)} {a : S → Cardinal.{u}}

theorem sorted_iff :
    Sorted (pairs zf) (labelCode (setPresentation S) a) ↔ StrictMono a := by
  let e := setPresentation S
  constructor
  · intro sorted i j ij
    exact ord_lt_ord.mp (ordinals.lt.mp (sorted _ _ _ _
      (ordinals.point_lt.mpr (show i.val < j.val from ij))
      (labelEntry e a i) (labelEntry e a j)))
  intro mono x y r s xy xr ys
  obtain ⟨i, rfl, rfl⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp xr
  obtain ⟨j, rfl, rfl⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp ys
  exact ordinals.into (ord_lt_ord.mpr (mono (show i < j from ordinals.point_lt.mp xy)))

theorem progressive_iff {X : Type u} {A : V.{u}.Domain} (e : Presents X A)
    {b : X → Cardinal.{u}} :
    Progressive (pairs zf) A (labelCode e b) ↔ ∀ i, #X < b i := by
  constructor
  · exact fun p i => e.smaller_iff.mp (p _ _ (labelEntry e b i))
  intro p x r xr
  obtain ⟨i, rfl, rfl⟩ := (entry e.code (fun i => ordinals.val (b i).ord) _ _).mp xr
  exact e.smaller_iff.mpr (p i)

theorem represented_iff :
    Rep (pairs zf) (ordinals.val Ordinal.omega0) (ordinals.val μ.ord)
      (ordinals.val ρ.ord) (ordinals.val τ.ord) ↔ Represented μ ρ τ := by
  constructor
  · rintro ⟨inf, cf, X, b, U, F, sub, size, lab, sorted, co, prog, fil, pr, sees, space, scale⟩
    have rt := regular_read inf cf
    let S := ordinals.row μ.ord X
    have eq : subset S = X := subset_row sub
    rw [← eq] at size lab prog fil space
    let e := setPresentation S
    obtain ⟨c, hr, below, rfl⟩ := labels_read e lab
    obtain ⟨J, proper, rfl⟩ := idealOfCode e fil pr
    have mono := sorted_iff.mp sorted
    have high := (unbounded_iff e).mp co
    have tails := (sees_iff e).mp sees
    have ha : Factors c μ := by
      refine ⟨hr, below, ?_⟩
      intro ξ lt
      obtain ⟨i, hi⟩ := high ξ lt
      exact ⟨i, fun _ le => hi.trans_le (mono.monotone le)⟩
    refine ⟨rt, S, c, J, (e.bound_iff ρ).mp size, mono, ha, (progressive_iff e).mp prog,
      proper, ?_, (viaScale_iff e hr below space proper rt).mp scale⟩
    intro i
    exact J.eventually_mono (tails _ (below i)) fun _ lt => (mono.lt_iff_lt.mp lt).le
  rintro ⟨rt, S, c, J, size, mono, ha, prog, proper, tails, tcf⟩
  let e := setPresentation S
  obtain ⟨F, space⟩ := spaceExists sg_project_zfc (ordinals.val μ.ord) (subset S) (labelCode e c)
  refine ⟨ordinals.infinite rt.aleph0_le, ordinals.regular rt, subset S, labelCode e c,
    filterCode e (SetIdeal.dual J), F, inOrdinal S, (e.bound_iff _).mpr size,
    labels_of_regular e ha.regular ha.below, sorted_iff.mpr mono, (unbounded_iff e).mpr ?_,
    (progressive_iff e).mpr prog, filterOfCode e _,
    (code_proper_iff e _).mpr ((SetIdeal.dual_neBot_iff J).mpr proper),
    (sees_iff e).mpr ?_, space, (viaScale_iff e ha.regular ha.below space proper rt).mpr tcf⟩
  · intro ξ lt
    obtain ⟨i, hi⟩ := ha.tend ξ lt
    exact ⟨i, hi i le_rfl⟩
  intro ξ lt
  obtain ⟨i, hi⟩ := ha.tend ξ lt
  exact J.eventually_mono (tails i) hi

end InfinitaryCombinatorics.DoddJensen.Products
