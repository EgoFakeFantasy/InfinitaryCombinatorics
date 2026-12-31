import Formalizations.UniversalNull.OpenDemands
import Formalizations.UniversalNull.GroveColumns

/-! The two open conditions on the forest and the pinned tuple have
a common realization precisely when their common prefix permits one. -/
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

open Birth
variable {F : Type} [Fintype F] {ν : Measure Input} {c : F → Cell}
    (s : Installed (Point T) ν c)

theorem grove_rectangle {U : Set (Grove f)} {V : Set (FibrePoint f F)}
    (h : IsOpen U) (k : IsOpen V) :
    (groveCol f hi F).left (region h) ⊓ (groveCol f hi F).right (region k) ≠ ⊥ ↔
      ∃ x ∈ U, ∃ z ∈ V, x.root = z.root := by
  rw [ne_eq,compatible_rectangle,inf_comm,← project_inf_eq_bot,
    ← (catStone R).injective.eq_iff,InfHomClass.map_inf,BotHomClass.map_bot,
    tuple_project,Grove.base_project,← region_inter,← ne_eq,region_ne]
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,⟨x,hx,e⟩⟩
    exact ⟨_,hx,_,hz,e⟩
  rintro ⟨x,hx,z,hz,e⟩
  exact ⟨_,⟨_,hz,rfl⟩,⟨_,hx,e⟩⟩

def arranged (x : Grove f) (z : FibrePoint f F) (e : x.root = z.root) : Grove f :=
  ⟨x.root,s.w x.tree z.slot,fun y => by
    by_cases a : y ∈ support c
    · obtain ⟨i,h⟩ := mem_iUnion.mp a
      rw [s.pin _ _ i _ h,z.agree,e]
    obtain ⟨y,rfl⟩ := (show y ∈ range (rekey s.d) by rw [rekey_range,s.cover]; exact a)
    rw [s.rest,x.agree]⟩

def Arranges (θ : BoundedLatticeHom (GroveBA f) (pinnedGrove f F)) : Prop :=
  ∀ {U : Set (Grove f)} {V : Set (FibrePoint f F)} {W : Set (Grove f)}
    (h : IsOpen U) (k : IsOpen V) (m : IsOpen W),
    (∀ x ∈ U, ∀ z ∈ V, ∀ e : x.root = z.root, arranged f s x z e ∈ W) →
    (groveCol f hi F).left (region h) ⊓ (groveCol f hi F).right (region k) ≤ θ (region m)

theorem arrange_state : ∃ θ, Arranges f hi s θ := by
  let P := {U : Set (Grove f) // IsOpen U} × {V : Set (FibrePoint f F) // IsOpen V}
  let v (p : P) := (groveCol f hi F).left (region p.1.property) ⊓
    (groveCol f hi F).right (region p.2.property)
  let S (p : P) := {w | ∃ x ∈ p.1.val, ∃ z ∈ p.2.val,
    ∃ e : x.root = z.root, arranged f s x z e = w}
  obtain ⟨θ,h⟩ := open_demands v S
    ⟨(⟨univ,isOpen_univ⟩,⟨univ,isOpen_univ⟩),by
      change (groveCol f hi F).left ⊤ ⊓ (groveCol f hi F).right ⊤ = ⊤
      simp⟩ (by
      intro p n
      obtain ⟨x,a,z,b,e⟩ := (grove_rectangle f hi p.1.property p.2.property).mp n
      exact ⟨_,x,a,z,b,e,rfl⟩) (by
      intro p q
      refine ⟨(⟨_,p.1.property.inter q.1.property⟩,⟨_,p.2.property.inter q.2.property⟩),?_,?_⟩
      · dsimp only [v]
        rw [region_inter p.1.property q.1.property,region_inter p.2.property q.2.property,
          InfHomClass.map_inf,InfHomClass.map_inf]
        exact le_of_eq (inf_inf_inf_comm _ _ _ _)
      rintro _ ⟨x,⟨a,b⟩,z,⟨c,d⟩,e,rfl⟩
      exact ⟨⟨x,a,z,c,e,rfl⟩,x,b,z,d,e,rfl⟩)
  refine ⟨θ,?_⟩
  intro U V W hU hV hW m
  apply h (⟨U,hU⟩,⟨V,hV⟩) hW
  rintro _ ⟨x,a,z,b,e,rfl⟩
  exact m x a z b e

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
