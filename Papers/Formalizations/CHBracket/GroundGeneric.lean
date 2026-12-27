import Formalizations.CHBracket.GroundOrder

/-!
# An actual generic filter over the transitive ground

A dense set in the collapse lifts to an ambient dense set by reflection
of a possible failure of density. The point is required to meet only
those dense sets whose codes are in the ground family.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey
open InfinitaryCombinatorics.Forcing.Boolean
namespace SetForcing
variable {A : Type} [CompleteBooleanAlgebra A] {G : Ground}

def filterSet (G : Ground) (U : Point A) : 𝕍 :=
  ZFSet.range fun x : {a : conditions G A // U.holds a.val} => point x.val

theorem filter_iff (U : Point A) (z : 𝕍) :
    z ∈ filterSet G U ↔ ∃ x : conditions G A, U.holds x.val ∧ point x = z := by
  rw [filterSet,ZFSet.mem_range]
  exact ⟨fun ⟨x,t⟩ => ⟨_,x.property,t⟩,fun ⟨x,t,e⟩ => ⟨⟨x,t⟩,e⟩⟩

theorem pos {U : Point A} {b : A} (h : U.holds b) : b ≠ ⊥ := by
  rintro rfl
  exact U.bot h

namespace OrderClosed
variable (h : OrderClosed G A) (U : Point A)

def poset : Poset G.result where
  P := h.P
  R := h.R
  internal := ⟨(G.part.val ⟨_,h.dom⟩).property,(G.part.val ⟨_,h.rel⟩).property⟩
  nonempty := ⟨_,(h.point_mem ⟨_,h.top⟩).mpr (pos U.top)⟩
  pairs := by
    intro z hz
    obtain ⟨x,y,m,l,rfl⟩ := (h.mem_R _).mp hz
    exact ⟨_,(h.point_mem x).mpr m,_,(h.point_mem y).mpr (ne_bot_of_le_ne_bot m l),rfl⟩
  refl := by
    intro z hz
    obtain ⟨x,m,rfl⟩ := (h.mem_P _).mp hz
    exact h.entry x x m le_rfl
  trans := by
    intro x y z r s
    obtain ⟨a,b,m,l,rfl,rfl⟩ := (h.reads _ _).mp r
    obtain ⟨c,d,_,k,e,rfl⟩ := (h.reads _ _).mp s
    obtain rfl := point_inj e
    exact h.entry a d m (l.trans k)
  antisymm := by
    intro x y r s
    obtain ⟨a,b,_,l,rfl,rfl⟩ := (h.reads _ _).mp r
    obtain ⟨c,d,_,k,e,f⟩ := (h.reads _ _).mp s
    obtain rfl := point_inj e
    obtain rfl := point_inj f
    exact congrArg point (Subtype.ext (le_antisymm l k))

theorem lift_dense {d : G.X} (m : Dense (h.poset U) (G.col d)) :
    DenseIn (SetForcing.trace A d.val) := by
  apply h.reflect _ d.property
  intro x hx nz
  let a : conditions G A := ⟨x,hx⟩
  obtain ⟨z,t,w⟩ := m.2 _ ((h.point_mem a).mpr nz)
  obtain ⟨b,c,k,l,rfl,e⟩ := (h.reads _ _).mp w
  obtain rfl := point_inj e
  exact ⟨_,b.property,k,l,(G.mem (marked b) d).mp t⟩

theorem generic (g : Generic (conditions G A) (labelSets A ⁻¹' G.X) U) :
    IsGeneric (h.poset U) (filterSet G U) where
  subset := by
    intro z m
    obtain ⟨a,t,rfl⟩ := (filter_iff _ _).mp m
    exact (h.point_mem _).mpr (pos t)
  nonempty := ⟨_,(filter_iff _ _).mpr ⟨⟨_,h.top⟩,U.top,rfl⟩⟩
  upward := by
    intro x m y r
    obtain ⟨a,t,rfl⟩ := (filter_iff _ _).mp m
    obtain ⟨b,c,_,l,e,rfl⟩ := (h.reads _ _).mp r
    obtain rfl := point_inj e
    exact (filter_iff _ _).mpr ⟨c,U.mono t l,rfl⟩
  directed := by
    intro x m y n
    obtain ⟨a,t,rfl⟩ := (filter_iff _ _).mp m
    obtain ⟨b,u,rfl⟩ := (filter_iff _ _).mp n
    let c : conditions G A := ⟨_,h.inf _ a.property _ b.property⟩
    have v : U.holds c.val := (U.inf _ _).mpr ⟨t,u⟩
    exact ⟨_,(filter_iff _ _).mpr ⟨c,v,rfl⟩,h.entry c a (pos v) inf_le_left,
      h.entry c b (pos v) inf_le_right⟩
  meets := by
    intro D t k
    obtain ⟨d,rfl⟩ := ZFSet.mem_range.mp t
    obtain ⟨c,u,v,r⟩ := g _ (h.trace _ d.property) (h.lift_dense U (d := d) k)
    exact ⟨_,(filter_iff _ _).mpr ⟨⟨c,u⟩,v,rfl⟩,(G.mem (marked ⟨c,u⟩) d).mpr r⟩

end OrderClosed
end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
