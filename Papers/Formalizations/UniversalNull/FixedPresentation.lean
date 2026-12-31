import Formalizations.UniversalNull.FixedRectangleColumn
import Formalizations.UniversalNull.FamilyOrbit

/-! A canonical presentation of the fixed algebra, obtained with the
existing forcing completion. The projection is orbit saturation. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
variable {A B C : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra C]

abbrev FixedPos (α : Dynamics A) := {p : A // p ≠ ⊥ ∧ ∀ g, α.map g p = p}
abbrev FixedBA (α : Dynamics A) := Completion (FixedPos α)

theorem fixed_presentation (α : Dynamics A) :
    ∃ i : CompleteLatticeHom (FixedBA α) A, Function.Injective i ∧
      (∀ p : FixedPos α, i (cone p) = p.val) ∧
      (∀ x, x ∈ range i ↔ ∀ g, α.map g x = x) := by
  let k := fun p : FixedPos α => p.val
  have fk : ∀ p g, α.map g (k p) = k p := fun p => p.property.2
  have gen := invariant_span k α fk fun p n h => ⟨⟨p,n,h⟩,n,le_rfl⟩
  have comp (p q : FixedPos α) : Disjoint (k p) (k q) ↔ Disjoint (cone p) (cone q) := by
    rw [disjoint_iff,disjoint_iff]
    apply not_iff_not.mp
    change k p ⊓ k q ≠ ⊥ ↔ cone p ⊓ cone q ≠ ⊥
    rw [cone_compat]
    constructor
    · intro n
      exact ⟨⟨k p ⊓ k q,n,fun g => by rw [InfHomClass.map_inf,fk,fk]⟩,inf_le_left,inf_le_right⟩
    rintro ⟨t,l,r⟩ h
    exact t.property.1 (bot_unique ((le_inf (show t.val ≤ k p from l) r).trans_eq h))
  obtain ⟨f,hf,s,ran⟩ := fixed_compare cone k α.map cone_span fk gen comp
  obtain ⟨i,hi,_⟩ := fixed_column α.map α.one α.mul f s ran
  exact ⟨i,fun p q h => f.injective (by rwa [hi,hi] at h),
    fun p => (hi _).trans (hf p),by rw [show ⇑i = ⇑f from funext hi]; exact ran⟩

def fixedIn (α : Dynamics A) := (fixed_presentation α).choose

theorem fixedIn_inj (α : Dynamics A) : Function.Injective (fixedIn α) :=
  (fixed_presentation α).choose_spec.1

theorem fixedIn_cone (α : Dynamics A) (p : FixedPos α) : fixedIn α (cone p) = p.val :=
  (fixed_presentation α).choose_spec.2.1 p

theorem fixedIn_range (α : Dynamics A) (p : A) :
    p ∈ range (fixedIn α) ↔ ∀ g, α.map g p = p :=
  (fixed_presentation α).choose_spec.2.2 p

theorem fixedIn_fixed (α : Dynamics A) (g : Move) (x : FixedBA α) :
    α.map g (fixedIn α x) = fixedIn α x := (fixedIn_range α _).mp ⟨x,rfl⟩ g

theorem fixedIn_orbit (α : Dynamics A) (p : A) :
    (⨆ g, α.map g p) = fixedIn α (project (fixedIn α) p) :=
  orbit_projection (fixedIn α) α.map α.one α.mul (fixedIn_range α) p

variable (i : CompleteLatticeHom A C) (j : CompleteLatticeHom B C)
    (inj : Function.Injective j) (sub : ∀ a, i a ∈ range j)

include inj sub in
theorem factor_eq (a : A) : j (project j (i a)) = i a := by
  obtain ⟨b,h⟩ := sub a
  rw [← h,project_map j inj]

def factorColumn : CompleteLatticeHom A B where
  toFun a := project j (i a)
  map_sSup' s := by
    apply inj
    rw [factor_eq i j inj sub,map_sSup,map_sSup,image_image]
    simp only [factor_eq i j inj sub]
  map_sInf' s := by
    apply inj
    rw [factor_eq i j inj sub,map_sInf,map_sInf,image_image]
    simp only [factor_eq i j inj sub]

theorem factor_comm (a : A) : j (factorColumn i j inj sub a) = i a :=
  factor_eq i j inj sub _

theorem factor_inj (hi : Function.Injective i) : Function.Injective (factorColumn i j inj sub) :=
  fun _ _ h => hi (by simpa only [factor_comm] using congrArg j h)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
