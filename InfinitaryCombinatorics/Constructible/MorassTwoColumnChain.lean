import InfinitaryCombinatorics.Constructible.MorassTwoLocalCompletion
import InfinitaryCombinatorics.Constructible.MorassTwoIndividualRank

/-! # External chains in the columns of L

A lower bound can be witnessed by a strictly increasing sequence of
coded columns. Its graph is not required to belong to L. In the reverse
direction the ranking already constructed in L bounds its order type.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
variable {M : Structure.{v}} {D : M.Domain}
variable {E : Coordinates M} {H θ : E.Axis.{u}}


namespace Universe
variable {α β γ ξ η : Ordinal.{u}} {D U G r p i x u₀ : L.{u}.Domain}

def ColumnChain (D U p r : L.{u}.Domain) (ξ : Ordinal.{u}) : Prop :=
  ∃ f : ξ.ToType → L.{u}.Domain,
    (∀ a, Column_d D U p (f a) ∧ ColumnLt_d (f a) r) ∧
      ∀ a b, a < b → ColumnLt_d (f a) (f b)

theorem columnChain_iff (h : RegularInL α)
    (ctx : Along innerZF D (inner.val α) U G (inner.val α) p)
    (col : Column_d D U p r) :
    BelowColumn_d D U p r (inner.val ξ) ↔ ColumnChain D U p r ξ := by
  constructor
  · rintro ⟨H,all,inc⟩
    choose f g k l using fun a : ξ.ToType => all _ (inner.point_mem a)
    exact ⟨f,fun i => ⟨k i,l i⟩,fun i j m =>
      inc _ (inner.point_mem j) _ (inner.point_lt.mpr m) _ _ (g i) (g j)⟩
  rintro ⟨f,inside,inc⟩
  obtain ⟨T,w,b⟩ := ctx.collapse h.base.choice inner.omega (bounded_omega h.base)
  obtain ⟨v,t⟩ := b.get col
  obtain ⟨δ,rfl⟩ := inner_ordinals (b.1.mem (b.mem t))
  have get (a : ξ.ToType) : ∃ i : δ.ToType, Rd_entry_d (f a) (inner.point i) T := by
    obtain ⟨z,q⟩ := b.get (inside a).1
    obtain ⟨i,rfl⟩ := inner.points ((b.lt q t).mp (inside a).2)
    exact ⟨i,q⟩
  choose g hit using get
  have mono : StrictMono g := fun {a c} l =>
    inner.point_lt.mp ((b.lt (hit a) (hit c)).mp (inc a c l))
  have le : typeLT ξ.ToType ≤ typeLT δ.ToType :=
    Ordinal.type_le_iff'.mpr ⟨⟨⟨g,mono.injective⟩,fun {_ _} => mono.lt_iff_lt⟩⟩
  rw [type_toType,type_toType] at le
  exact (b.below_iff ctx t (inner.ordinal ξ)).mpr
    (Le_d.of_sub innerZF (inner.ordinal ξ) (inner.ordinal δ) (inner.le.mpr le))

def TallColumn (α ξ : Ordinal.{u}) (D U G i u₀ x : L.{u}.Domain) : Prop :=
  ∃ p r, Ancestors_d G (inner.val α) x p ∧ Column_d D U p r ∧
    Rd_entry_d i u₀ r ∧ ColumnChain D U p r ξ

theorem tallColumn_iff (h : RegularInL α) {N : L.{u}.Domain}
    (a : AtTop innerZF (inner.val α) (inner.val β) D U G N) :
    TallMark_d D U G (inner.val α) i u₀ x (inner.val ξ) ↔ TallColumn α ξ D U G i u₀ x := by
  constructor
  · rintro ⟨p,r,q,c,m,v⟩
    exact ⟨p,r,q,c,m,(columnChain_iff h (a.along q) c).mp v⟩
  rintro ⟨p,r,q,c,m,v⟩
  exact ⟨p,r,q,c,m,(columnChain_iff h (a.along q) c).mpr v⟩

end Universe
end InfinitaryCombinatorics.Constructible
