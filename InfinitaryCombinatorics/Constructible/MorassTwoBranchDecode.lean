import InfinitaryCombinatorics.Constructible.MorassTwoBranchRead

/-! # Recovering a native forest from an internal plan

Use all rows of the table. The edge relation is precisely existence
of an internal transition. Each selected graph represents the entire
corresponding order embedding.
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

variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {Γ κ : Ordinal.{u}}
variable {B : M.Domain} {d : OrdinalForest κ Γ}

theorem forestPlan_iff :
    ForestPlan_d (E.val κ) (E.val Γ) B ↔
      ∃ d : OrdinalForest κ Γ, E.ReadsForest B d := by
  refine ⟨?_,fun ⟨_,a⟩ => a.plan⟩
  intro a
  have cells (i : Γ.ToType) : ∃ w < κ, ∃ A, Cell_d B (E.point i) (E.val w) A := by
    obtain ⟨_,_,c⟩ := a.rows.cell (E.point_mem i)
    obtain ⟨w,l,rfl⟩ := (E.members κ _).mp (a.small (E.point_mem i) c)
    exact ⟨w,l,_,c⟩
  choose w narrow rows using cells
  let edge (i j : Γ.ToType) := ∃ t, Map_d B (E.point i) (E.point j) t
  have cmp (i j : Γ.ToType) (e : edge i j) :
      ∃ f : (w i).ToType ↪o (w j).ToType, ∃ t,
        Map_d B (E.point i) (E.point j) t ∧ E.Represents t f := by
    obtain ⟨_,ci⟩ := rows i
    obtain ⟨_,cj⟩ := rows j
    obtain ⟨_,m⟩ := e
    obtain ⟨f,r⟩ := represents_iff.mpr (a.arrow (E.point_mem j) ci cj m)
    exact ⟨f,_,m,r⟩
  choose leg spec using cmp
  have lt {i j} : edge i j → i < j := fun ⟨_,m⟩ => E.point_lt.mp m.1
  refine ⟨⟨E.le.mp a.2.1,w,narrow,edge,lt,leg,?_,?_,?_⟩,a.rows,fun _ m _ _ _ => a.unique m,
    rows,fun e => ⟨_,e⟩,spec⟩
  · intro i j k ik jk ij
    obtain ⟨_,m,p⟩ := spec i k ik
    obtain ⟨_,n,q⟩ := spec j k jk
    obtain ⟨_,v,r⟩ := a.factor (E.point_mem k) m n (E.point_lt.mpr ij)
    have u : edge i j := ⟨_,v⟩
    obtain ⟨_,b,c⟩ := spec i j u
    obtain rfl := a.unique (E.point_mem j) v b
    exact ⟨u,(c.product_iff q p).mp r⟩
  · intro k j last
    obtain ⟨_,_,m,b⟩ := a.parent (E.point_mem j) (E.last.mpr last)
    obtain ⟨i,_,rfl⟩ := E.below m.1
    refine ⟨i,⟨_,m⟩,?_⟩
    rintro r ⟨_,n⟩
    rcases b _ _ n with eq|l
    · exact (E.point_inj eq).le
    exact (E.point_lt.mp l).le
  rintro j ⟨i,ij⟩ last
  have lim := E.point_limit ij last
  have jg := E.point_mem j
  constructor
  · intro k kj
    obtain ⟨_,_,m,l⟩ := a.often jg lim (E.point_lt.mpr kj)
    obtain ⟨r,_,rfl⟩ := E.below m.1
    exact ⟨r,⟨_,m⟩,E.point_lt.mp l⟩
  intro z
  obtain ⟨_,cj⟩ := rows j
  obtain ⟨_,_,_,m,e⟩ := a.covers jg lim cj (E.point_mem z)
  obtain ⟨k,_,rfl⟩ := E.below m.1
  have kj : edge k j := ⟨_,m⟩
  obtain ⟨_,n,r⟩ := spec k j kj
  obtain rfl := a.unique jg m n
  exact ⟨k,kj,(r.range_iff z).mpr ⟨_,e⟩⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
