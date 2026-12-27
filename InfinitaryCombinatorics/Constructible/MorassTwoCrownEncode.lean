import InfinitaryCombinatorics.Constructible.MorassTwoCrownLegs

/-! # Recovering a terminal plan from a cone

The common target and the arrows are read in the same table. Only the bound
on the new width and an internal successor index are needed at the last row.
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
namespace Ordinals

variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {κ θ δ ν : Ordinal.{u}}
variable {Γ B P D T J Y L F W g : M.Domain} {d : OrdinalDiagram κ κ}

variable {q : OrdinalCone d δ}

theorem ReadsCone.plan (a : E.ReadsCone Γ B d q) (kt : κ < θ) (dt : δ < θ) :
    TerminalPlan_d (E.val κ) (E.val θ) (E.val δ) Γ B := by
  have k := E.into kt
  have o := E.ordinal θ
  have p := a.chain.plan
  have h := KP.successor_isOrdinal (ZF.modelsKP E.zf) (E.ordinal κ) a.last
  refine ⟨a.last,p,⟨h,?_,a.rows,?_,?_,?_,?_,?_,?_⟩,a.width⟩
  · intro j jg
    rcases pred_cases E.zf a.last jg with rfl|jk
    · exact k
    exact o.transitive _ k _ jk
  · intro j jg w A c
    rcases pred_cases E.zf a.last jg with rfl|jk
    · rw [a.cell c]
      exact E.into dt
    exact o.transitive _ k _ (p.small jk c)
  · intro j jg i ij
    rcases pred_cases E.zf a.last jg with rfl|jk
    · obtain ⟨i,rfl⟩ := E.points ij
      obtain ⟨_,m,_⟩ := a.leg i
      exact ⟨_,m⟩
    exact p.leg jk ij
  · intro j jg i t s
    rcases pred_cases E.zf a.last jg with rfl|jk
    · exact a.unique _ _ _
    exact p.unique jk
  · intro j jg i u w A C t ci cj m
    rcases pred_cases E.zf a.last jg with rfl|jk
    · obtain ⟨i,rfl⟩ := E.points m.1
      rw [a.chain.cell ci,a.cell cj]
      exact (a.represents m).arrow
    exact p.arrow jk ci cj m
  · intro j jg l i t s r m n v
    rcases pred_cases E.zf a.last jg with rfl|jk
    · obtain ⟨i,rfl⟩ := E.points n.1
      obtain ⟨l,rfl⟩ := E.points v.1
      exact ((a.chain.represents m).product_iff (a.represents n) (a.represents v)).mpr
        (q.compose l i (E.point_lt.mp m.1))
    exact p.product jk m n v
  intro j jg lim w C c z zw
  rcases pred_cases E.zf a.last jg with rfl|jk
  · rw [a.cell c] at zw
    obtain ⟨z,rfl⟩ := E.points zw
    obtain ⟨i,u⟩ := q.cover z
    obtain ⟨_,m,e⟩ := a.leg i
    obtain ⟨_,v⟩ := (e.range_iff z).mp u
    exact ⟨_,_,_,m,v⟩
  exact p.covers jk lim c zw

theorem terminalPlan_iff (base : Base E.zf (E.val omega0) (E.val κ)) (kt : κ < θ) :
    TerminalPlan_d (E.val κ) (E.val θ) (E.val δ) Γ B ↔
      δ < θ ∧ ∃ d : OrdinalDiagram κ κ, ∃ q : OrdinalCone d δ, E.ReadsCone Γ B d q :=
  ⟨fun p => ⟨E.lt.mp p.small,read_cone base p⟩,fun ⟨dt,_,_,a⟩ => a.plan kt dt⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
