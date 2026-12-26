import InfinitaryCombinatorics.Constructible.MorassDimensions
import InfinitaryCombinatorics.Constructible.MorassTwoArrows
import InfinitaryCombinatorics.Principles.MorassTwo.Pattern
import MorassTwoLevelPieces

/-! # Marking on the actual points of the diagram

The model can be externally ill-founded. The same arrow codes witness
an edge and a split, including their endpoint parameters.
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
variable {i j k t : H.ToType}

theorem edge_iff (p q : Point C.native) :
    Edge_d D (E.point p.level) (E.point p.val) (E.point q.level) (E.point q.val) ↔
      ∃ a : Arrow C.native, a.Takes p q := by
  constructor
  · rintro ⟨g,m,v⟩
    obtain ⟨a,r,s,rfl⟩ := C.decode_leg (i := p.level) (j := q.level) m
    exact ⟨a,r.symm,s.symm,C.code_value a v⟩
  rintro ⟨a,r,s,d⟩
  rw [r,s,← d]
  exact ⟨C.code a,C.leg_code a,C.rep_code a _ (r ▸ p.mem)⟩

theorem marking_iff :
    OftenMarked_d D (E.point t) ↔ CofinalMarking C.native t := by
  constructor
  · intro a p pt b bt
    obtain ⟨k,kt,bk,v,d,e⟩ :=
      a _ (E.point_lt.mpr pt) _ (C.label_d.mpr p.mem) _ (E.point_lt.mpr bt)
    obtain ⟨r,rt,rfl⟩ := E.below kt
    obtain ⟨y,m,rfl⟩ := C.label_of_code d.label
    let q : Point C.native := ⟨r,y,m⟩
    exact ⟨q,rt,E.point_lt.mp bk,(C.critical_code q rt).mp d,(C.edge_iff p q).mp e⟩
  intro a i it u l b bt
  obtain ⟨j,jt,rfl⟩ := E.below it
  obtain ⟨x,m,rfl⟩ := C.label_of_code l
  obtain ⟨r,rt,rfl⟩ := E.below bt
  let p : Point C.native := ⟨j,x,m⟩
  obtain ⟨q,qt,rq,d,e⟩ := a p jt r rt
  exact ⟨_,E.point_lt.mpr qt,E.point_lt.mpr rq,_,
    (C.critical_code q qt).mpr d,(C.edge_iff p q).mpr e⟩

theorem reset_iff :
    Reset_d D (E.point i) (E.point j) ↔ RigidStep C.native i j := by
  constructor
  · rintro ⟨s,w,A,c,f⟩
    refine ⟨E.last.mp s,?_⟩
    rintro a rfl rfl x m eq y n
    have fixed := C.rep_code a x m
    rw [eq] at fixed
    have l := C.rows.stage.point (E.point_mem _) c (C.label_d.mpr n)
    exact C.code_value a (f _ _ (C.leg_code a) fixed _ l)
  rintro ⟨s,h⟩
  obtain ⟨w,A,c⟩ := C.rows.stage.cell (E.point_mem i)
  refine ⟨E.last.mpr s,w,A,c,?_⟩
  intro g x m xx
  obtain ⟨a,rfl,rfl,rfl⟩ := C.decode_leg (i := i) (j := j) m
  obtain ⟨v,l,rfl⟩ := C.label_of_code (C.rows.stage.bounds (E.point_mem _) m xx).1
  have fix := h a rfl rfl v l (C.code_value a xx)
  intro y yw
  obtain ⟨z,u,rfl⟩ := C.label_of_code ⟨w,A,c,yw⟩
  have q := C.rep_code a z u
  rw [show a.fn z = z from fix u] at q
  exact q

theorem resets_iff :
    ResetsThrough_d D (E.point t) ↔ CofinalResets C.native t := by
  constructor
  · intro a j jt lim i ij
    obtain ⟨k,kj,ik,r,rj,c⟩ :=
      a _ (E.le_d.mpr jt) (E.point_limit ij lim) _ (E.point_lt.mpr ij)
    obtain ⟨x,xj,rfl⟩ := E.below kj
    obtain ⟨y,yj,rfl⟩ := E.below rj
    exact ⟨x,xj,E.point_lt.mp ik,y,yj,C.reset_iff.mp c⟩
  intro a j jt lim i ij
  obtain ⟨b,bt,rfl⟩ := E.at_most jt
  obtain ⟨x,xb,rfl⟩ := E.below ij
  obtain ⟨k,kb,xk,r,rb,s⟩ := a b bt (E.no_last lim) x xb
  exact ⟨_,E.point_lt.mpr kb,E.point_lt.mpr xk,_,E.point_lt.mpr rb,C.reset_iff.mpr s⟩

theorem pattern_iff :
    Pattern_d D (E.point t) ↔ Prepared C.native t :=
  ⟨fun a => ⟨C.marking_iff.mp a.1,C.resets_iff.mp a.2⟩,
   fun h => ⟨C.marking_iff.mpr h.marks,C.resets_iff.mpr h.resets⟩⟩


theorem short_iff :
    Short_d D (E.point t) ↔ MorassTwo.Short C.native t := by
  constructor
  · intro h a at' lim
    obtain ⟨_,l,high⟩ := h _ (E.point_lt.mpr at') (E.point_limit a.lt lim) _ _ (C.leg_code a)
    obtain ⟨y,m,rfl⟩ := C.label_of_code l
    exact ⟨y,m,fun x n => E.point_lt.mp (high _ _ (C.rep_code a x n))⟩
  intro h j jt lim i f leg
  obtain ⟨b,bt,rfl⟩ := E.below jt
  obtain ⟨r,_,rfl⟩ := E.below leg.1
  obtain ⟨e,rfl,rfl,rfl⟩ := C.decode_leg (i := r) (j := b) leg
  obtain ⟨y,m,high⟩ := h e bt (E.no_last lim)
  refine ⟨_,C.label_d.mpr m,?_⟩
  intro x z p
  obtain ⟨w,n,rfl,rfl⟩ := C.code_pair e p
  exact E.point_lt.mpr (high _ n)

theorem short_of_resets (a : CofinalResets C.native t) :
    MorassTwo.Short C.native t := by
  have s := C.rows.stage
  have sub := s.ord.transitive _ (E.point_mem t)
  have st : Stage E.zf D (E.point t) := ⟨s.ord.mem (E.point_mem t),
    ⟨⟨fun _ m => s.diag.1.1 _ (sub _ m),fun _ m => s.diag.1.2 _ (sub _ m)⟩,
      fun _ m => s.diag.2 _ (sub _ m)⟩⟩
  exact C.short_iff.mp ((C.resets_iff.mpr a).resets.short st)

end Drawing

namespace Chart
variable {O : Ordinals.{u,v} M} {α β : Ordinal.{u}}
variable (C : Chart O D (Order.succ α) β) (h : C.Laws)

theorem prepared_iff :
    Pattern_d D (O.val α) ↔ Prepared (C.native h) ⊤ := by
  rw [← O.top_point α]
  exact (C.picture h).pattern_iff (t := (⊤ : (Order.succ α).ToType))

theorem short_of_prepared (q : Prepared (C.native h) ⊤) :
    MorassTwo.Short (C.native h) ⊤ :=
  (C.picture h).short_of_resets (t := (⊤ : (Order.succ α).ToType)) q.resets

end Chart

end InfinitaryCombinatorics.Constructible
