import InfinitaryCombinatorics.Constructible.NativeStatement

/-! # Successor comparison and the obstruction to transferring square

An internal successor either coincides with the native one or
has native cardinality κ. In the latter case no external collapse
of the internal successor to κ has a constructible graph. -/

noncomputable section
namespace InfinitaryCombinatorics.Constructible

open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen
open InfinitaryCombinatorics.Jensen.Square

universe u v

open YesMetaZFC.Model.SmallGraph

namespace Universe
variable {θ α β : Ordinal.{u}} {κ : Cardinal.{u}}

theorem SuccessorInL.unique (h : SuccessorInL α θ) (g : SuccessorInL α β) : θ = β :=
  le_antisymm (le_of_not_gt fun l => (lt_irrefl β) ((g β).mpr ((h β).mp l)))
    (le_of_not_gt fun l => (lt_irrefl θ) ((h θ).mpr ((g θ).mp l)))

theorem SuccessorInL.lt (h : SuccessorInL α θ) : α < θ :=
  (h α).mpr ((injects_iff _ _).mp
    (ZF.exists_inclusionInjection innerZF (pairs innerZF) (inner.le.mpr le_rfl)))

theorem SuccessorInL.le (h : SuccessorInL κ.ord θ) : θ ≤ (Order.succ κ).ord := by
  obtain ⟨_,b,t⟩ := successor_in_L κ
  exact (h.unique t).le.trans b

theorem SuccessorInL.agrees (h : SuccessorInL κ.ord θ) :
    θ = (Order.succ κ).ord ↔ κ < θ.card := by
  refine ⟨fun e => by rw [e,card_ord]; exact Order.lt_succ _,fun b => ?_⟩
  exact h.le.eq_or_lt.resolve_right fun l => b.not_ge (Order.lt_succ_iff.mp (lt_ord.mp l))

theorem SuccessorInL.smaller (h : SuccessorInL κ.ord θ) :
    θ < (Order.succ κ).ord ↔ θ.card = κ := by
  have l : κ ≤ θ.card := by
    simpa using Ordinal.card_le_card h.lt.le
  rw [lt_ord,Order.lt_succ_iff]
  exact ⟨fun t => t.antisymm l,fun e => e.le⟩

theorem SuccessorInL.no_collapse (h : SuccessorInL α θ) (f : θ.ToType ↪ α.ToType) :
    ¬ L_d (M := V) (injection f) :=
  fun g => (lt_irrefl θ) ((h θ).mpr ⟨f,g⟩)

/-- A witness to failure of successor agreement, with the actual system in L. -/
theorem drop_of_not_square (hk : ℵ₀ ≤ κ) (n : ¬ JensenSquare κ) :
    ∃ θ : Ordinal.{u}, κ.ord < θ ∧ θ < (Order.succ κ).ord ∧
      SuccessorInL κ.ord θ ∧ SquareInL κ.ord θ ∧
      ∃ e : θ.ToType ≃ κ.ord.ToType, ¬ L_d (M := V) (injection e.toEmbedding) := by
  obtain ⟨t,l,h,s⟩ := square_at_cardinal hk
  have b := l.eq_or_lt.resolve_left fun e => n (jensenSquare_of_successor hk (e ▸ h))
  have card : #t.ToType = #κ.ord.ToType := by
    rw [mk_toType,mk_ord_toType]
    exact h.smaller.mp b
  obtain ⟨e⟩ := Cardinal.eq.mp card
  exact ⟨t,h.lt,b,h,s,e,h.no_collapse _⟩

end Universe

end InfinitaryCombinatorics.Constructible
