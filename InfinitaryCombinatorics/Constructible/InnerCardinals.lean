import InfinitaryCombinatorics.Constructible.InnerInjections

/-! # Native formulas for the internal cardinal parameters

The initiality and Hartogs conditions inspect exactly the injections
whose full graphs belong to L. The ordinal length is left free. -/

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

def InfiniteCardinalInL (α : Ordinal.{u}) : Prop :=
  omega0 ≤ α ∧ ∀ β < α, ¬ InjectsInL α β

def SuccessorInL (α θ : Ordinal.{u}) : Prop :=
  ∀ β : Ordinal.{u}, β < θ ↔ InjectsInL β α

theorem infinite_iff (α : Ordinal.{u}) :
    L.IsInfiniteCardinal (pairs innerZF) (inner.val omega0) (inner.val α) ↔
      InfiniteCardinalInL α := by
  constructor
  · rintro ⟨c,b⟩
    have l := (ZF.omega_cardinal_l _ innerZF inner.omega).eq_or_mem_of_cardinalLessOrEqual
      innerZF (pairs innerZF) c b
    refine ⟨inner.le.mp (Fine.or_sub c.1 l),?_⟩
    intro β ba j
    exact c.2 _ (inner.into ba)
      (ZF.equinumerous_of_cardinalLessOrEqual innerZF (pairs innerZF)
        (ZF.exists_inclusionInjection innerZF (pairs innerZF) (inner.le.mpr ba.le))
        ((injects_iff α β).mpr j))
  rintro ⟨w,c⟩
  refine ⟨⟨inner.ordinal _,?_⟩,ZF.exists_inclusionInjection innerZF (pairs innerZF)
    (inner.le.mpr w)⟩
  intro b m g
  obtain ⟨β,t,rfl⟩ := (inner.members _ _).mp m
  obtain ⟨f,h⟩ := g.symm innerZF (pairs innerZF)
  exact c β t ((injects_iff _ _).mp ⟨f,h.1⟩)

theorem successor_iff (α θ : Ordinal.{u}) :
    L.IsHartogsNumber (pairs innerZF) (inner.val θ) (inner.val α) ↔ SuccessorInL α θ := by
  refine ⟨fun h β => inner.lt.symm.trans ((h.2 _ (inner.ordinal β)).trans (injects_iff β α)),
    fun h => ⟨inner.ordinal _,?_⟩⟩
  intro b o
  obtain ⟨β,rfl⟩ := inner_ordinals o
  exact inner.lt.trans ((h β).trans (injects_iff β α).symm)

theorem InfiniteCardinalInL.of_cardinal (h : ℵ₀ ≤ κ) : InfiniteCardinalInL κ.ord :=
  (infinite_iff _).mp (inner.infinite h)

theorem successor_in_L (κ : Cardinal.{u}) :
    ∃ θ : Ordinal.{u}, θ ≤ (Order.succ κ).ord ∧ SuccessorInL κ.ord θ := by
  obtain ⟨θ,b,t⟩ := inner.hartogs_index κ
  exact ⟨θ,b,(successor_iff _ _).mp t⟩

end Universe

end InfinitaryCombinatorics.Constructible
