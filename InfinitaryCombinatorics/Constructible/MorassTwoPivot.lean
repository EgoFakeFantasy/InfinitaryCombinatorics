import MorassTwoPivotLaw
import InfinitaryCombinatorics.Constructible.MorassTwoLongTowers
import InfinitaryCombinatorics.Principles.MorassTwo.Pivot

/-! # Exact readings of first movements and fixed initial segments

Changing the code for the lower arrow is unnecessary. Read its
endpoints and all its values on the same represented diagram.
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
namespace Drawing
variable (C : Drawing E D H θ)
variable {a b c i j k : H.ToType} {m n r x y z : M.Domain}

namespace Reads
variable {C} {f : Embedding (C.native) a b}
variable (R : C.Reads m f)
include R

theorem fixes_through_iff (ia : i < a) :
    FixesThrough_d D (E.point i) m ↔ f.FixesThrough i := by
  obtain ⟨w,_,s⟩ := KP.ordinal_successor_l (ZF.modelsKP E.zf) ((E.ordinal H).mem (E.point_mem i))
  obtain ⟨j,rfl⟩ := E.successor_index s ia
  have last := E.last.mp s
  have ja := E.le_d.mp (Le_d.succ_le E.zf s ((E.ordinal H).mem (E.point_mem j))
    ((E.ordinal H).mem (E.point_mem a)) (E.point_lt.mpr ia))
  have pred {z} : M.mem z (E.point j) ↔ Le_d z (E.point i) := Le_d.pred E.zf s
  constructor
  · intro h
    have t := (R.fixed_iff ja).mp ⟨fun _ p => h.1 _ (pred.mp p),
      fun _ p _ => h.2.1 _ _ (pred.mp p),fun _ p _ _ => h.2.2 _ _ _ (pred.mp p)⟩
    exact ⟨fun _ p => t.level _ (p.trans_lt last.1),fun _ p => t.point _ (p.trans_lt last.1),
      fun _ p => t.arrow _ (p.trans_lt last.1)⟩
  intro h
  have t := (R.fixed_iff ja).mpr ⟨fun _ p => h.level _ (last.2 _ p),
    fun _ p => h.point _ (last.2 _ p),fun _ p => h.arrow _ (last.2 _ p)⟩
  exact ⟨fun _ p => t.1 _ (pred.mpr p),fun _ _ p => t.2.1 _ (pred.mpr p) _,
    fun _ _ _ p => t.2.2 _ (pred.mpr p) _ _⟩

theorem pivot_iff (e : Arrow C.native) :
    Pivot_d D (E.point a) m (E.point e.src) (E.point e.dst) (C.code e) ↔ f.Pivot e := by
  constructor
  · rintro ⟨xa,h,_,fix,t⟩
    have ia := E.le_d.mp xa
    have eq := E.point_inj (R.level_eq ia h)
    exact ⟨ia,eq,(R.fixed_iff ia).mp fix,(R.first_iff ia rfl eq).mp t⟩
  intro q
  exact ⟨E.le_d.mpr q.source,q.target.symm ▸ R.level _ q.source,C.leg_code e,
    (R.fixed_iff q.source).mpr q.fixed,(R.first_iff q.source rfl q.target).mpr q.first⟩

theorem read_pivot (p : Pivot_d D (E.point a) m x y z) :
    ∃ e : Arrow C.native, x = E.point e.src ∧ y = E.point e.dst ∧ z = C.code e ∧ f.Pivot e := by
  obtain ⟨i,l,rfl⟩ := E.at_most p.1
  obtain rfl := R.level_eq l p.2.1
  obtain ⟨e,rfl,h,rfl⟩ := C.decode_leg p.2.2.1
  refine ⟨e,rfl,congrArg E.point h.symm,rfl,(R.pivot_iff e).mp ?_⟩
  rw [h]
  exact p

theorem unique_pivot_iff : UniquePivot_d D (E.point a) m ↔ f.HasPivot := by
  constructor
  · rintro ⟨x,y,z,q,h,_,unique⟩
    obtain ⟨e,rfl,rfl,rfl,p⟩ := R.read_pivot q
    refine ⟨e,p,E.le_d.mp h,?_⟩
    intro d hd
    obtain ⟨s,t,w⟩ := unique _ _ _ ((R.pivot_iff d).mpr hd)
    exact C.code_inj (E.point_inj s) (E.point_inj t) w
  rintro ⟨e,p,h,unique⟩
  have q := (R.pivot_iff e).mpr p
  have oa := (E.ordinal H).mem (E.point_mem a)
  refine ⟨_,_,_,q,E.le_d.mpr h,R.embedding.cut oa q.1 q.2.1,?_⟩
  intro x y z d
  obtain ⟨t,rfl,rfl,rfl,ht⟩ := R.read_pivot d
  obtain rfl := unique t ht
  exact ⟨rfl,rfl,rfl⟩

end Reads

namespace ReadsFamily
variable {C} {J : E.Axis.{u}} {U : M.Domain} {S : Stages C.native J.ToType}
variable (rep : C.ReadsFamily U S.θ S.F)
include rep

theorem upper : UpperDiagram E.zf D (E.val H) U (E.val J) := by
  refine ⟨C.rows.stage,E.ordinal _,rep.write,?_⟩
  intro j jh b B c
  obtain ⟨k,rfl⟩ := E.points jh
  exact (rep.width c).symm ▸ E.point_mem (S.θ k)

theorem pivots_iff : Pivots_d D U (E.val J) ↔ S.Pivots := by
  constructor
  · intro h i j ij g p
    obtain ⟨_,l,w⟩ := rep.put ij p
    obtain ⟨_,ci⟩ := rep.cell i
    exact w.unique_pivot_iff.mp (h _ (E.point_mem j) _ l.1 _ _ _ ci l)
  intro h j jh i ij a A f ci l
  obtain ⟨y,rfl⟩ := E.points jh
  obtain ⟨x,xy,rfl⟩ := E.below ij
  obtain rfl := rep.width ci
  obtain ⟨g,p,w⟩ := rep.get l
  exact w.unique_pivot_iff.mpr (h xy g p)

theorem old_levels_iff : OldLevels_d D U (E.val J) ↔ S.OldLevels := by
  constructor
  · intro h i j ij g p x xa ya
    obtain ⟨_,l,w⟩ := rep.put ij p
    obtain ⟨_,ci⟩ := rep.cell i
    obtain ⟨eq,t⟩ := h _ (E.point_mem j) _ l.1 _ _ _ _ _ ci l
      (E.point_lt.mpr xa) (E.point_lt.mpr ya) (w.level x xa.le)
    exact (w.fixes_through_iff xa).mp (eq.symm ▸ t)
  intro h j jh i ij a A f x y ci l xa ya xy
  obtain ⟨k,rfl⟩ := E.points jh
  obtain ⟨d,dk,rfl⟩ := E.below ij
  obtain rfl := rep.width ci
  obtain ⟨g,p,w⟩ := rep.get l
  obtain ⟨z,lz,rfl⟩ := E.below xa
  obtain rfl := w.level_eq lz.le xy
  have t := h dk g p z lz (E.point_lt.mp ya)
  have eq := t.level _ le_rfl
  rw [eq]
  exact ⟨rfl,(w.fixes_through_iff lz).mpr t⟩

theorem all_left : S.Spans := rep.spans_iff.mp rep.upper.spans

theorem pivots : S.Pivots :=
  rep.pivots_iff.mp (fun _ kh _ _ _ _ _ => rep.upper.unique_pivot kh)

end ReadsFamily
end Drawing
end InfinitaryCombinatorics.Constructible
