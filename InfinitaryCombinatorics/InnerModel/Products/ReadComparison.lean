import InfinitaryCombinatorics.InnerModel.Products.ReadFilter
import InfinitaryCombinatorics.InnerModel.Products.ReadScale

/-! # The same comparison on the same reduced product -/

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
variable {X : Type u} {A F : V.{u}.Domain} (e : Presents X A)
  {μ τ : Cardinal.{u}} {a : X → Cardinal.{u}} {J : SetIdeal X}

theorem sees_iff :
    Sees (pairs zf) (ordinals.val μ.ord) (labelCode e a) (filterCode e (SetIdeal.dual J)) ↔
      ∀ ξ < μ, J.Eventually fun i => ξ < a i := by
  constructor
  · intro sees ξ lt
    obtain ⟨Y, yu, large⟩ := sees _ (ordinals.into (ord_lt_ord.mpr lt))
    obtain ⟨S, sm, rfl⟩ := (inFilter e _ Y).mp yu
    refine J.eventually_mono (show J.Eventually (· ∈ S) from sm) ?_
    intro i hi
    obtain ⟨r, ir, xr⟩ := large _ ((e.belongs S i).mpr hi)
    obtain ⟨j, eq, rfl⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp ir
    obtain rfl := e.inj eq
    exact ord_lt_ord.mp (ordinals.lt.mp xr)
  intro sees x xm
  obtain ⟨ξ, lt, rfl⟩ := (ordinals.members _ _).mp xm
  let S := {i | ξ.card < a i}
  have sm : S ∈ SetIdeal.dual J := sees ξ.card (lt_ord.mp lt)
  refine ⟨_, (inFilter e _ _).mpr ⟨S, sm, rfl⟩, ?_⟩
  intro z m
  obtain ⟨i, hi, rfl⟩ := (e.inSet S z).mp m
  exact ⟨_, labelEntry e a i, ordinals.into (lt_ord.mpr hi)⟩

theorem viaLt_iff (f g : PCF.Section a) :
    ViaLt (pairs zf) (filterCode e (SetIdeal.dual J)) (sectionCode e f) (sectionCode e g) ↔
      J.Eventually fun i => f i < g i := by
  constructor
  · rintro ⟨Y, yu, large⟩
    obtain ⟨S, sm, rfl⟩ := (inFilter e _ Y).mp yu
    exact J.eventually_mono (show J.Eventually (· ∈ S) from sm) fun i hi =>
      ordinals.point_lt.mp (large _ ((e.belongs S i).mpr hi) _ _
        (sectionEntry e f i) (sectionEntry e g i))
  intro h
  let S := {i | f i < g i}
  have sm : S ∈ SetIdeal.dual J := h
  refine ⟨_, (inFilter e _ _).mpr ⟨S, sm, rfl⟩, ?_⟩
  intro z m x y zx zy
  obtain ⟨i, hi, rfl⟩ := (e.inSet S z).mp m
  have val (d : PCF.Section a) {v} (ev : V.PairMember (pairs zf) (e.code i) v (sectionCode e d)) :
      v = ordinals.point (d i) := by
    obtain ⟨j, eq, rfl⟩ := (entry e.code (fun j => ordinals.point (d j)) _ _).mp ev
    obtain rfl := e.inj eq
    rfl
  rw [val f zx, val g zy]
  exact ordinals.point_lt.mpr hi

theorem viaScale_iff (hr : ∀ i, (a i).IsRegular) (below : ∀ i, a i < μ)
    (space : Space (pairs zf) (ordinals.val μ.ord) A (labelCode e a) F)
    (proper : J.IsProper) (ht : τ.IsRegular) :
    ViaScale (pairs zf) (filterCode e (SetIdeal.dual J)) F (ordinals.val τ.ord) ↔
      HasTrueCofinality (frame a J) (length τ) :=
  readStrict e hr below space proper ht (ViaLt (pairs zf) (filterCode e (SetIdeal.dual J)))
    (viaLt_iff e)

end InfinitaryCombinatorics.DoddJensen.Products
