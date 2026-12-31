import Formalizations.UniversalNull.PathQuotients
import Formalizations.UniversalNull.GeneralQuotients

/-! A fresh copy of the first upper algebra is a common base. No strict
state on its quotient over the old fixed algebra is assumed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open Relative

variable {R W H : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
    [CompleteBooleanAlgebra H] {f : CompleteLatticeHom R W}
    {G : Type*} [Group G] [Countable G] (α : FixedAction G f)

include α in
theorem orbit_self : ∃ p, StrictName (foot f f) p :=
  StrictName.orbit f f (boolean_state_strict (BoundedLatticeHom.id W)) α.act
    (orbit_projection f α.act α.unit α.mul α.fixed) (fun _ => rfl)

include α in
theorem copy_strict (c : Columns f f) (fi : Function.Injective f) :
    Nonempty (Over c.left) ∧ Nonempty (Over c.right) := by
  obtain ⟨_,hp⟩ := orbit_self α
  obtain ⟨p,h,_⟩ := c.pushLeft fi hp
  obtain ⟨q,k,_⟩ := c.pushRight hp
  exact ⟨⟨⟨p,h⟩⟩,⟨⟨q,k⟩⟩⟩

include α in
theorem copy_endpoint (fi : Function.Injective f) {e : CompleteLatticeHom W H}
    (ei : Function.Injective e) (s : Over e) (d : Columns (e.comp f) f) :
    Nonempty (Over d.left) ∧ Nonempty (Over d.right) := by
  obtain ⟨c⟩ := columns f f fi fi
  obtain ⟨⟨p⟩,⟨q⟩⟩ := copy_strict α c fi
  obtain ⟨_,_,h⟩ := PathSquare.extend_both c d ei (fun _ => rfl) s q
  exact ⟨enlarge_factor c d fi (ei.comp fi) e (fun _ => rfl) p,h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
