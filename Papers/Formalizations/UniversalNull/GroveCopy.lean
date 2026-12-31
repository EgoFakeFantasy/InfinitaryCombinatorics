import Formalizations.UniversalNull.GroveProbability
import Formalizations.UniversalNull.RelativePair

/-! The top of the multiplied petal is the actual pinned algebra. The
same map of the petal commutes over its prefix and realizes the name. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)
variable (hi : Function.Injective f)

def groveCopy : CompleteLatticeHom T (pinnedGrove f Unit) :=
  (groveCol f hi Unit).right.comp (asComplete (tupleSingle f))

theorem groveCopy_inj : Function.Injective (groveCopy f hi) :=
  (groveCol f hi Unit).injR.comp (tupleSingle f).injective

theorem groveCopy_base (r : R) :
    groveCopy f hi (f r) = (groveCol f hi Unit).left (Grove.base f r) := by
  rw [groveCopy,CompleteLatticeHom.comp_apply,asComplete_apply,tupleSingle_over]
  exact ((groveCol f hi Unit).comm (Grove.base_inj f hi) r).symm

theorem groveCopy_prob (p : Over f) : Nonempty (Over (groveCopy f hi)) := by
  obtain ⟨v⟩ := grove_probability f hi p
  obtain ⟨q,h,_⟩ := (groveCol f hi Unit).toRight v.property
  exact ⟨(Over.equiv (tupleSingle f)).follow (b := (groveCol f hi Unit).right) ⟨q,h⟩⟩

theorem groveCopy_product (c : Columns f (Grove.base f)) :
    ∃ e : ProductBA f (Grove.base f) ≃o pinnedGrove f Unit,
      (∀ t, e (c.left t) = groveCopy f hi t) ∧
      ∀ y, e (c.right y) = (groveCol f hi Unit).left y := by
  let β : Dynamics (pinnedGrove f Unit) :=
    ⟨fun _ => OrderIso.refl _,fun _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨g,gi,l,r,h⟩ := fixed_rectangle_column c (groveCopy f hi)
    (groveCol f hi Unit).left β (fun _ _ => rfl) (fun _ _ => rfl) (by
      intro t y
      rw [groveCopy,CompleteLatticeHom.comp_apply,asComplete_apply,inf_comm,
        compatible_rectangle,single_project,compatible_rectangle,inf_comm y,
        ← project_inf_eq_bot,inf_comm t,← project_inf_eq_bot,inf_comm]) (by
      intro v n _
      obtain ⟨y,u,m,l⟩ := (groveCol f hi Unit).dense v n
      obtain ⟨t,rfl⟩ := (tupleSingle f).surjective u
      exact ⟨t,y,by rw [inf_comm]; exact m,by rw [inf_comm]; exact l⟩)
  let j : ProductBA f (Grove.base f) ↪o pinnedGrove f Unit :=
    ⟨⟨g,gi⟩,by
      intro a b
      change g a ≤ g b ↔ a ≤ b
      rw [← inf_eq_left,← InfHomClass.map_inf,gi.eq_iff,inf_eq_left]⟩
  exact ⟨OrderIso.ofSurjective j (fun p => (h p).mpr (fun _ => rfl)),l,r⟩

variable {M : Type u} [CompleteBooleanAlgebra M]

theorem groveCopy_prefix (p : Over f) (g : CompleteLatticeHom M T) (ig : Function.Injective g) :
    PathSquare g ((groveCopy f hi).comp g) (CompleteLatticeHom.id _) (groveCopy f hi) := by
  obtain ⟨q⟩ := groveCopy_prob f hi p
  exact PathSquare.fixed_lower ig (groveCopy_inj f hi) q

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
