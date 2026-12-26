import InfinitaryCombinatorics.Constructible.GraphUniverse.Families
import InfinitaryCombinatorics.Constructible.MorassInL
import YesMetaZFC.SetTheory.Card.Cofinality.Existence
import YesMetaZFC.SetTheory.Card.Cofinality.SubsetSequence

/-! # Cofinality in the full graph universe

The lower bound works for any ordinal coding. For the other inequality
put an actual small cofinal subset in the full graph universe, then
use the cofinal subsequence theorem there.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u

variable {α : Ordinal.{u}} {δ : Cardinal.{u}} {d : V.{u}.Domain}

theorem cofinalSubset (lim : V.IsLimitOrdinal (ordinals.val α))
    {S : Set α.ToType} (co : IsCofinal S) :
    V.IsCofinalSubset (subset S) (ordinals.val α) := by
  refine ⟨lim, inOrdinal S, fun y => ⟨fun m => ?_, ?_⟩⟩
  · obtain ⟨z, zm, yz⟩ := lim.2.2 y m
    obtain ⟨i, rfl⟩ := ordinals.points m
    obtain ⟨j, rfl⟩ := ordinals.points zm
    obtain ⟨t, st, jt⟩ := co j
    exact ⟨_, (mem_subset _ _).mpr ⟨t, st, rfl⟩,
      ordinals.point_lt.mpr ((ordinals.point_lt.mp yz).trans_le jt)⟩
  · rintro ⟨x, m, yx⟩
    exact lim.1.transitive x (inOrdinal S x m) y yx

/-- A cofinality code in the full universe has the native value. -/
theorem cofinality_read (h : V.IsCofinality (pairs zf) d (ordinals.val α)) :
    d = ordinals.val α.cof.ord := by
  obtain ⟨δ, rfl⟩ := initial h.1
  obtain ⟨f, s⟩ := h.2.1
  have low : α.cof ≤ δ := by
    simpa only [card_ord] using ordinals.cof_le_card_of_sequence s
  obtain ⟨S, co, e⟩ := Order.exists_cof_eq α.ToType
  have sub := cofinalSubset s.isLimitOrdinal co
  obtain ⟨g, seq, inS⟩ := ZF.cofinal_subset_sequence_l (pairs zf) zf h sub
  have inj := seq.isSetInjectionFromTo zf (pairs zf)
  have high : V.CardinalLessOrEqual (pairs zf) (ordinals.val δ.ord) (subset S) := by
    refine ⟨g, ⟨inj.1.1, inj.1.2.1, ?_⟩, inj.2⟩
    intro i im
    obtain ⟨x, _, ix⟩ := inj.1.2.2 i im
    exact ⟨x, inS i x ix, ix⟩
  have bound := ((Presents.ordinal _).le_iff (setPresentation S)).mp high
  rw [mk_ord_toType, e, Ordinal.cof_toType] at bound
  rw [le_antisymm bound low]

theorem cofinality_iff (lim : V.IsLimitOrdinal (ordinals.val α)) :
    V.IsCofinality (pairs zf) d (ordinals.val α) ↔ d = ordinals.val α.cof.ord := by
  refine ⟨cofinality_read, fun e => ?_⟩
  obtain ⟨x, hx⟩ := ZF.cofinality_exists_l (pairs zf) zf lim
  rw [e, ← cofinality_read hx]
  exact hx

end InfinitaryCombinatorics.DoddJensen
