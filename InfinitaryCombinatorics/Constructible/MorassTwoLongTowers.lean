import InfinitaryCombinatorics.Constructible.MorassTwoRowRules

/-! # All proper stages on one native pair of tables

Use one axis for κ as the index order, the lower level order and
the label bound. The represented ordinals may be externally
ill-founded. The specialization to L uses actual ordinals and
retains the cardinal arithmetic of L.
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
namespace Coordinates
variable (E : Coordinates M) (K : E.Axis.{u})
variable {U P : M.Domain}

/-- Only the two size predicates use the internal cardinal comparison. -/
def ProperPair (D U : M.Domain) : Prop :=
  NarrowLevels_d D (E.val K) (E.val K) ∧
  (∀ i, M.mem i (E.val K) → Light_d (pairs E.zf) (E.val K) U i) ∧
  ∃ C : Drawing E D K K, ∃ S : Stages C.native K.ToType,
    C.ReadsFamily U S.θ S.F ∧ S.Spans ∧ ∀ x, ∃ i, x < S.θ i

theorem proper_pair_iff :
    ProperTables_d (pairs E.zf) (E.val K) D U ↔ E.ProperPair K D U := by
  constructor
  · rintro ⟨d,n,t,sp,c,w⟩
    have row : RowDomain E D K K := by
      refine ⟨⟨E.ordinal _,d⟩,?_⟩
      rintro i x ⟨_,_,v,m⟩
      exact (E.ordinal K).transitive _ (n _ (E.point_mem i) _ _ v) _ m
    obtain ⟨S,r⟩ := (row.picture.stages_iff (J := K) c.1).mp t
    exact ⟨n,w,row.picture,S,r,r.spans_iff.mp sp,r.cofinal_rows_iff.mp c⟩
  rintro ⟨n,w,C,S,r,sp,c⟩
  exact ⟨C.rows.stage.diag,n,r.write,r.spans_iff.mpr sp,r.cofinal_rows_iff.mpr c,w⟩

def LongTower (P D U : M.Domain) : Prop :=
  NarrowLevels_d D (E.val K) (E.val K) ∧
  (∀ i, M.mem i (E.val K) → Light_d (pairs E.zf) (E.val K) U i) ∧
  ∃ C : Drawing E D K K, ∃ S : Stages C.native K.ToType,
    C.ReadsFamily U S.θ S.F ∧ S.Spans ∧ (∀ x, ∃ i, x < S.θ i) ∧
    ∀ j, C.RowRule S P j

theorem long_tower_iff :
    (ProperTables_d (pairs E.zf) (E.val K) D U ∧
      ∀ j, M.mem j (E.val K) → Respects_d P D U j) ↔ E.LongTower K P D U := by
  rw [E.proper_pair_iff K]
  constructor
  · rintro ⟨⟨n,w,C,S,r,sp,c⟩,p⟩
    exact ⟨n,w,C,S,r,sp,c,fun j => r.row_rule_iff.mp (p _ (E.point_mem j))⟩
  rintro ⟨n,w,C,S,r,sp,c,p⟩
  refine ⟨⟨n,w,C,S,r,sp,c⟩,?_⟩
  intro j l
  obtain ⟨i,rfl⟩ := E.points l
  exact r.row_rule_iff.mpr (p i)

theorem long_tower {w : M.Domain} (base : Base E.zf w (E.val K)) (P : M.Domain) :
    ∃ D U, E.LongTower K P D U := by
  obtain ⟨D,U,s,r⟩ := long_towers base P
  exact ⟨D,U,(E.long_tower_iff K).mp ⟨s,fun _ m => (r _ m).2⟩⟩

theorem LongTower.tower_at {E : Coordinates M} {K : E.Axis.{u}} (s : E.LongTower K P D U)
    (i : K.ToType) : ∃ N L a, E.NativeTower (E.val K) D N U L (E.point i) a := by
  have t := ((E.long_tower_iff K).mpr s).1
  obtain ⟨N,L,a,q,_⟩ := t.tower (E.ordinal K) (E.point_mem i)
  exact ⟨N,L,a,(E.tower_iff (E.ordinal K)).mp q⟩

end Coordinates

namespace Universe
variable {α : Ordinal.{u}}

theorem long_tower_in_L (h : RegularInL α) (P : L.{u}.Domain) :
    ∃ D U, inner.coordinates.LongTower (inner.axis α) P D U :=
  inner.coordinates.long_tower (inner.axis α) h.base P

theorem tower_in_L {i : Ordinal.{u}} (h : RegularInL α) (l : i < α) :
    ∃ D N U L' a, inner.coordinates.NativeTower (inner.val α) D N U L' (inner.val i) a := by
  obtain ⟨D,N,U,L',a,t⟩ := all_towers h.base (inner.into l)
  exact ⟨D,N,U,L',a,(inner.coordinates.tower_iff h.base.ord).mp t⟩

end Universe
end InfinitaryCombinatorics.Constructible
