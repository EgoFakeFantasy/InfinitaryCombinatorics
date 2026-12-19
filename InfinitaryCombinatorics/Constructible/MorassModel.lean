import InfinitaryCombinatorics.Constructible.MorassFrames
import InfinitaryCombinatorics.Constructible.InnerStatement
import MorassLongChain

/-! # Two-way reading in the constructible model

Every index is a native ordinal. Regularity is tested in the specified
model, and the terminal ordinal is its own successor cardinal.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square

universe u v
variable {M : Structure.{v}} {H θ : Ordinal.{u}} {D : M.Domain}
variable {E : Ordinals.{u,v} M}

namespace Universe
variable {α θ : Ordinal.{u}}

def RegularInL (α : Ordinal.{u}) : Prop :=
  omega0 < α ∧ L.IsRegularCardinal (pairs innerZF) (inner.val α)

theorem RegularInL.base (h : RegularInL α) :
    Base innerZF (inner.val omega0) (inner.val α) :=
  ⟨js_zfc_l innerZF (zfl.2 _ .constructible),inner.omega,inner.into h.1,h.2⟩

theorem morass_iff (h : RegularInL α) (t : SuccessorInL α θ) :
    Realized inner α θ ↔ Exists_d (pairs innerZF) (inner.val α) (inner.val θ) :=
  realized_iff h.base (inner.lt.mp (h.base.next ((successor_iff _ _).mpr t)).1).le

theorem morass_statement_in_L_iff :
    V.{u}.SatisfiesSentence (Thinning.inL Morass.statement) ↔
    ∀ α θ : Ordinal.{u}, RegularInL α → SuccessorInL α θ → Realized inner α θ := by
  rw [relativized_iff,Morass.statement_iff innerZF]
  constructor
  · intro d α θ h t
    exact (morass_iff h t).mpr (d _ _ _ inner.omega
      ⟨h.2.isCardinal,inner.into h.1⟩ h.2 ((successor_iff _ _).mpr t))
  intro d w k t hw hk r ht
  obtain rfl := hw.eq_l innerZF.1 inner.omega
  obtain ⟨a,rfl⟩ := inner_ordinals r.isCardinal.1
  obtain ⟨b,rfl⟩ := inner_ordinals ht.1
  have h : RegularInL a := ⟨inner.lt.mp hk.2,r⟩
  have s := (successor_iff a b).mp ht
  exact (morass_iff h s).mp (d a b h s)

/-- Apply the internal construction in the inner model and return a native diagram. -/
theorem native_of_chain (h : RegularInL α) (t : SuccessorInL α θ)
    {D Q : L.{u}.Domain}
    (d : Diagram_d D (inner.val α)) (w : NarrowLevels_d D (inner.val α) (inner.val α))
    (s : Straighten_d D (inner.val α)) (c : Chain_d D (inner.val α) Q)
    (large : ¬ L.CardinalLessOrEqual (pairs innerZF) Q (inner.val α)) :
    Realized inner α θ := by
  obtain ⟨B,_,_,r⟩ := c.complete h.base ((successor_iff _ _).mpr t) d w s large
  exact (morass_iff h t).mpr ⟨B,r⟩

end Universe

end InfinitaryCombinatorics.Constructible
