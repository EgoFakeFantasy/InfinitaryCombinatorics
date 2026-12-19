import InfinitaryCombinatorics.Constructible.Ordinals

/-! # Native cardinals inside an ordinal coding

An internal injection gives a genuine embedding of the native
underlying types. This direction suffices for the initiality of every
native cardinal. The reverse implication for injections will only
be used in the full small graph universe. -/

noncomputable section
namespace InfinitaryCombinatorics.Constructible

open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen
open InfinitaryCombinatorics.Jensen.Square

universe u v

namespace Ordinals
variable {M : Structure.{v}} (E : Ordinals.{u,v} M)
variable {α β θ : Ordinal.{u}} {κ : Cardinal.{u}}

theorem card_le (h : M.CardinalLessOrEqual (pairs E.zf) (E.val α) (E.val β)) :
    α.card ≤ β.card := by
  obtain ⟨F,fn,inj⟩ := h
  have get (x : α.ToType) : ∃ y : β.ToType, Rd_entry_d (E.point x) (E.point y) F := by
    obtain ⟨b,m,r⟩ := fn.2.2 _ (E.point_mem x)
    obtain ⟨y,rfl⟩ := E.points m
    exact ⟨y,r⟩
  choose f r using get
  rw [← mk_toType,← mk_toType]
  refine ⟨⟨f,?_⟩⟩
  intro x y e
  exact E.point_inj (inj _ _ _ (r x) (e.symm ▸ r y))

theorem cardinal (κ : Cardinal.{u}) : M.IsCardinal (pairs E.zf) (E.val κ.ord) := by
  refine ⟨E.ordinal _,?_⟩
  intro x m eq
  obtain ⟨α,h,rfl⟩ := (E.members _ _).mp m
  obtain ⟨f,g⟩ := eq.symm E.zf (pairs E.zf)
  have l := E.card_le (α := κ.ord) (β := α) ⟨f,g.1⟩
  rw [card_ord] at l
  exact (lt_ord.mp h).not_ge l

theorem infinite (h : ℵ₀ ≤ κ) :
    M.IsInfiniteCardinal (pairs E.zf) (E.val omega0) (E.val κ.ord) :=
  ⟨E.cardinal κ,ZF.exists_inclusionInjection E.zf (pairs E.zf)
    (E.le.mpr (omega0_le_ord.mpr h))⟩

theorem hartogs_bound {t : M.Domain}
    (ht : M.IsHartogsNumber (pairs E.zf) t (E.val κ.ord)) :
    M.MemberSubset t (E.val (Order.succ κ).ord) := by
  apply Fine.sub_of_not_lt E.zf ht.1 (E.ordinal _)
  intro m
  have h := E.card_le ((ht.2 _ (E.ordinal _)).mp m)
  rw [card_ord,card_ord] at h
  exact (Order.lt_succ _).not_ge h

/-- The Hartogs number in the smaller model can be strictly earlier.
Return its actual ordinal, without imposing agreement at κ⁺. -/
theorem hartogs_index (κ : Cardinal.{u}) :
    ∃ θ : Ordinal.{u}, θ ≤ (Order.succ κ).ord ∧
      M.IsHartogsNumber (pairs E.zf) (E.val θ) (E.val κ.ord) := by
  obtain ⟨t,ht⟩ := ZF.exists_hartogsNumber E.zf (pairs E.zf) (E.val κ.ord)
  have b := E.hartogs_bound ht
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP E.zf) ht.1
      (E.ordinal (Order.succ κ).ord) with e|l|l
  · exact ⟨_,le_rfl,e ▸ ht⟩
  · obtain ⟨θ,d,rfl⟩ := (E.members _ _).mp l
    exact ⟨θ,d.le,ht⟩
  exact (KP.mem_irrefl_d (ZF.modelsKP E.zf) _ (b _ l)).elim

end Ordinals

end InfinitaryCombinatorics.Constructible
