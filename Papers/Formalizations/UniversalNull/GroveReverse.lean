import Formalizations.UniversalNull.GroveProbability
import Formalizations.UniversalNull.InitialReverse

/-! A Boolean substitution on the completed relative product. The
orbit test uses the common support in the prefix algebra. -/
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

section
variable {Y M : Type u} [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra M]
    {f} {l : CompleteLatticeHom R Y} (c : Columns l f)
    (u : CompleteLatticeHom Y M) (v : CompleteLatticeHom T M)
    (e : ∀ r, v (f r) = u (l r))

include e in
theorem relative_sampler :
    ∃ θ : BoundedLatticeHom (ProductBA l f) M,
      (∀ y, θ (c.left y) = u y) ∧ (∀ t, θ (c.right t) = v t) := by
  obtain ⟨θ,s⟩ := extend_demands (fun p : Y × T => c.left p.1 ⊓ c.right p.2)
    (fun p => u p.1 ⊓ v p.2) ⟨(⊤,⊤),by simp⟩ (by
      rintro ⟨y,t⟩ h
      have z := (compatible_rectangle c y t).mp h
      apply bot_unique
      have lt := (OrderHomClass.mono v (le_map_project f t)).trans_eq (e _)
      refine (inf_le_inf (le_refl (u y)) lt).trans_eq ?_
      rw [← InfHomClass.map_inf,z,BotHomClass.map_bot]) (by
      rintro ⟨y,t⟩ ⟨z,w⟩
      refine ⟨(y ⊓ z,t ⊓ w),?_,?_⟩ <;>
        simp only [InfHomClass.map_inf] <;> exact le_of_eq (by ac_rfl))
  refine ⟨θ,dominate_eq (θ.comp c.left.toBoundedLatticeHom) u.toBoundedLatticeHom ?_,
    dominate_eq (θ.comp c.right.toBoundedLatticeHom) v.toBoundedLatticeHom ?_⟩
  · intro y
    simpa using s (y,⊤)
  intro t
  simpa using s (⊤,t)

include e in
theorem relative_sampler_hit (inj : Function.Injective v)
    (α : Dynamics Y) (β : Dynamics (ProductBA l f))
    (comm : ∀ g y, β.map g (c.left y) = c.left (α.map g y))
    (fix : ∀ g t, β.map g (c.right t) = c.right t)
    (sat : ∀ y, (⨆ g, α.map g y) = l (project l y))
    (θ : BoundedLatticeHom (ProductBA l f) M)
    (left : ∀ y, θ (c.left y) = u y) (right : ∀ t, θ (c.right t) = v t)
    (x : ProductBA l f) (nx : x ≠ ⊥) : ∃ g, θ (β.map g x) ≠ ⊥ := by
  obtain ⟨y,t,n,le⟩ := c.dense _ nx
  by_contra! no
  apply n
  rw [compatible_rectangle,inf_comm,← project_inf_eq_bot,inf_comm,
    project_inf_eq_bot,← inj.eq_iff,InfHomClass.map_inf,BotHomClass.map_bot,e,
    ← sat y,_root_.map_iSup,iSup_inf_eq]
  apply bot_unique
  refine iSup_le fun g => ?_
  have w := OrderHomClass.mono θ ((β.map g).monotone le)
  rw [InfHomClass.map_inf,comm,fix,InfHomClass.map_inf,left,right,no] at w
  exact w

end

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
