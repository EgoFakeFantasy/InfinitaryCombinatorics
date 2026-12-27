import InfinitaryCombinatorics.Constructible.MorassTwoNativeCrown
import InfinitaryCombinatorics.Principles.MorassTwo.OrdinalCone

/-! # Reading the terminal comparisons of a plan

Keep the table in the model when reading all the maps into its last row.
The order embeddings have a common target and cover it jointly.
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

structure ReadsCone (E : Ordinals.{u,v} M) (Γ B : M.Domain) (d : OrdinalDiagram κ κ)
    (q : OrdinalCone d δ) : Prop where
  chain : E.ReadsPlan B d
  last : M.SuccessorOf Γ (E.val κ)
  rows : Morass.Table_d B Γ
  unique : ∀ i t s, Map_d B i (E.val κ) t → Map_d B i (E.val κ) s → t = s
  width : ∃ C, Cell_d B (E.val κ) (E.val δ) C
  leg : ∀ i, ∃ t, Map_d B (E.point i) (E.val κ) t ∧ E.Represents t (q.leg i)

variable {q : OrdinalCone d δ}

theorem ReadsCone.cell (a : E.ReadsCone Γ B d q) {w C : M.Domain}
    (c : Cell_d B (E.val κ) w C) : w = E.val δ := by
  obtain ⟨_,s⟩ := a.width
  exact (a.rows.eq a.last.predecessor_mem c s).1

theorem ReadsCone.represents (a : E.ReadsCone Γ B d q) {i : κ.ToType} {t : M.Domain}
    (m : Map_d B (E.point i) (E.val κ) t) : E.Represents t (q.leg i) := by
  obtain ⟨_,n,r⟩ := a.leg i
  exact a.unique _ _ _ n m ▸ r

theorem read_cone (base : Base E.zf (E.val omega0) (E.val κ))
    (plan : TerminalPlan_d (E.val κ) (E.val θ) (E.val δ) Γ B) :
    ∃ d : OrdinalDiagram κ κ, ∃ q : OrdinalCone d δ, E.ReadsCone Γ B d q := by
  obtain ⟨d,a⟩ := ordinalPlan_iff.mp plan.2.1
  obtain ⟨s,_,t,_,c⟩ := plan
  have kg := s.predecessor_mem
  have cmp (i : κ.ToType) : ∃ u : (d.width i).ToType ↪o δ.ToType, ∃ b,
      Map_d B (E.point i) (E.val κ) b ∧ E.Represents b u := by
    obtain ⟨_,ci⟩ := a.width i
    obtain ⟨_,m⟩ := t.leg kg (E.point_mem i)
    obtain ⟨u,r⟩ := represents_iff.mpr (t.arrow kg ci c m)
    exact ⟨u,_,m,r⟩
  choose leg spec using cmp
  refine ⟨d,⟨leg,?_,?_⟩,a,s,t.rows,fun _ _ _ => t.unique kg,⟨_,c⟩,spec⟩
  · intro i j ij
    obtain ⟨_,m,p⟩ := a.leg i j ij
    obtain ⟨_,n,r⟩ := spec j
    obtain ⟨_,v,e⟩ := spec i
    exact (p.product_iff r e).mp (t.product kg m n v)
  intro z
  obtain ⟨_,_,_,m,e⟩ := t.covers kg base.lim c (E.point_mem z)
  obtain ⟨i,rfl⟩ := E.points m.1
  obtain ⟨_,n,r⟩ := spec i
  obtain rfl := t.unique kg m n
  exact ⟨i,(r.range_iff z).mpr ⟨_,e⟩⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
