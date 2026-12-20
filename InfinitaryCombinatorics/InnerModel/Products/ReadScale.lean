import InfinitaryCombinatorics.InnerModel.Products.ReadSections
import InfinitaryCombinatorics.PCF.GammaStrict

/-! # Reading an internal strict scale

The increasing and cofinal comparisons use the same ideal. Every member
of the internal function space is read back, also for the directedness
clause which quantifies over arbitrary families of size at most μ.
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
variable {X : Type u} {A F : V.{u}.Domain} (e : Presents X A)
  {μ τ : Cardinal.{u}} {a : X → Cardinal.{u}}

theorem properTags (pos : 0 < μ) (co : ∀ ξ < μ, ∃ i, ξ < a i) :
    (boundedTags a pos).IsProper := by
  rintro ⟨ξ, lt, bound⟩
  obtain ⟨i, hi⟩ := co ξ lt
  exact hi.not_ge (bound i trivial)

theorem seesTags (pos : 0 < μ) :
    ∀ ξ < μ, (boundedTags a pos).Eventually fun i => ξ < a i :=
  fun ξ lt => (tag_eventually_iff pos).mpr ⟨ξ, lt, fun _ h => h⟩

theorem directed_of_regular (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular)
    (below : ∀ i, a i < μ)
    (space : Space (pairs zf) (ordinals.val μ.ord) A (labelCode e a) F) :
    Directed (pairs zf) (ordinals.val μ.ord) (labelCode e a) F := by
  let rows := sections e below space
  intro B sub size
  obtain ⟨D, rfl⟩ := rows.readSet sub
  have card := ((rows.elements D).bound_iff μ).mp size
  obtain ⟨g, upper⟩ := strict_directed_of_tails hm hr (seesTags hm.pos) D
    (Order.lt_succ_iff.mpr card) (fun i => i.val)
  refine ⟨_, rows.point g, ?_⟩
  intro y ym
  obtain ⟨f, fd, rfl⟩ := (rows.inSet D y).mp ym
  exact (tailLt_iff e hm.pos below f g).mpr ((boundedTags a hm.pos).eventually_mono
    (upper ⟨f, fd⟩) (fun _ h => lt_of_not_ge h.2))

/-- Common reading of a strict scale. The two relation formulas used
below differ only in how they certify eventual comparison. -/
theorem readStrict {J : SetIdeal X} (hr : ∀ i, (a i).IsRegular) (below : ∀ i, a i < μ)
    (space : Space (pairs zf) (ordinals.val μ.ord) A (labelCode e a) F)
    (proper : J.IsProper) (ht : τ.IsRegular) (R : V.{u}.Domain → V.{u}.Domain → Prop)
    (read : ∀ f g : PCF.Section a, R (sectionCode e f) (sectionCode e g) ↔
      J.Eventually fun i => f i < g i) :
    (∃ S, V.IsSetFunctionFromTo (pairs zf) S (ordinals.val τ.ord) F ∧
      (∀ i j f g, V.mem i j → V.PairMember (pairs zf) i f S →
        V.PairMember (pairs zf) j g S → R f g) ∧
      ∀ f, V.mem f F → ∃ j g, V.PairMember (pairs zf) j g S ∧ R f g) ↔
      HasTrueCofinality (frame a J) (length τ) := by
  let levels := Presents.ordinal τ.ord
  let rows := sections e below space
  rw [tcf_iff_strict_sequence hr proper ht]
  constructor
  · rintro ⟨S, fn, inc, top⟩
    obtain ⟨d, rfl⟩ := levels.mapCode_read rows fn
    refine ⟨d, ?_, ?_⟩
    · intro i j ij
      exact (read (d i) (d j)).mp
        (inc _ _ _ _ (ordinals.point_lt.mpr ij) (levels.mapEntry rows d i)
          (levels.mapEntry rows d j))
    intro f
    obtain ⟨x, g, xg, fg⟩ := top _ (rows.point f)
    obtain ⟨i, rfl, rfl⟩ := (levels.readEntry rows).mp xg
    exact ⟨i, (read f (d i)).mp fg⟩
  rintro ⟨d, inc, top⟩
  refine ⟨_, levels.mapFunction rows d, ?_, ?_⟩
  · intro x y f g xy xf yg
    obtain ⟨i, rfl, rfl⟩ := (levels.readEntry rows).mp xf
    obtain ⟨j, rfl, rfl⟩ := (levels.readEntry rows).mp yg
    exact (read (d i) (d j)).mpr (inc (ordinals.point_lt.mp xy))
  intro x xm
  obtain ⟨f, rfl⟩ := (rows.mem x).mp xm
  obtain ⟨i, hi⟩ := top f
  exact ⟨_, _, levels.mapEntry rows d i, (read f (d i)).mpr hi⟩

/-- The singular product law uses the existing native true-cofinality
notion. The indexing set, labels and candidate length are all fixed. -/
theorem value_iff (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular)
    (below : ∀ i, a i < μ) (co : ∀ ξ < μ, ∃ i, ξ < a i) (ht : τ.IsRegular) :
    Value (pairs zf) (ordinals.val μ.ord) A (labelCode e a) (ordinals.val τ.ord) ↔
      HasTrueCofinality (frame a (boundedTags a hm.pos)) (length τ) := by
  have test {G} (sp : Space (pairs zf) (ordinals.val μ.ord) A (labelCode e a) G) :
      Scale (pairs zf) (ordinals.val μ.ord) (labelCode e a) G (ordinals.val τ.ord) ↔
        HasTrueCofinality (frame a (boundedTags a hm.pos)) (length τ) :=
    readStrict e hr below sp (properTags hm.pos co) ht
      (TailLt (pairs zf) (ordinals.val μ.ord) (labelCode e a)) (tailLt_iff e hm.pos below)
  constructor
  · rintro ⟨G, sp, _, sc⟩
    exact (test sp).mp sc
  intro tc
  obtain ⟨G, sp⟩ := spaceExists sg_project_zfc (ordinals.val μ.ord) A (labelCode e a)
  exact ⟨G, sp, directed_of_regular e hm hr below sp, (test sp).mpr tc⟩

end InfinitaryCombinatorics.DoddJensen.Products
