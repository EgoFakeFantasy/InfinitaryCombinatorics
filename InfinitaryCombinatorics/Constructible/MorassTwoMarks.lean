import InfinitaryCombinatorics.Constructible.MorassTwoStages
import InfinitaryCombinatorics.Constructible.MorassTwoMarkedCompletion
import InfinitaryCombinatorics.Constructible.MorassTwoNative

/-! # The mark test on the original diagram

Only the ordinary level projection and the sets of indices stay
coded. The two upper maps and the witnessing lower arrow are
native maps. The size comparison remains internal.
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


variable {J B : E.Axis.{u}} {U V X Y L₀ P : M.Domain}
namespace Drawing

def ThroughOld (C : Drawing E D H θ) (S : Stages C.native J.ToType)
    (V : M.Domain) (i : J.ToType) (p : Point C.native) (x y : M.Domain) : Prop :=
  ∃ j, i < j ∧ ∃ f ∈ S.F i j, ∃ g ∈ S.F i j,
    Rect_d V (E.point j) (E.point (f.level p.level)) (E.point (g.level p.level))
      (E.val J) x y ∧
    ∃ e : Arrow C.native, e.src = f.level p.level ∧ e.dst = g.level p.level ∧
      e.fn (f.point p).val = (g.point p).val

def SupportsMark (C : Drawing E D H θ) (S : Stages C.native J.ToType)
    (B : E.Axis.{u}) (V : M.Domain) (i : J.ToType) (p : Point C.native) (X : M.Domain) : Prop :=
  (∀ z : B.ToType, ∃ x : B.ToType, M.mem (E.point x) X ∧ z < x) ∧
  (∀ x, M.mem x X → M.mem x (E.val B) ∧ Edge_d V (E.point i) (E.point p.level) (E.val J) x) ∧
  ∀ x y : B.ToType, M.mem (E.point x) X → M.mem (E.point y) X → x < y →
    C.ThroughOld S V i p (E.point x) (E.point y)

def MarkSupports (C : Drawing E D H θ) (S : Stages C.native J.ToType)
    (B : E.Axis.{u}) (V : M.Domain) (i : J.ToType) (p : Point C.native) (P : M.Domain) : Prop :=
  (∀ X, M.mem X P → C.SupportsMark S B V i p X) ∧
  ∀ X, M.mem X P → ∀ Y, M.mem Y P → X ≠ Y →
    ∃ x y : B.ToType, M.mem (E.point x) X ∧ M.mem (E.point y) Y ∧ x < y ∧
      ¬ C.ThroughOld S V i p (E.point x) (E.point y)

namespace ReadsFamily
variable {C : Drawing E D H θ} {S : Stages C.native J.ToType}
variable {i : J.ToType} {p : Point C.native}
variable (r : C.ReadsFamily U S.θ S.F)
include r

theorem mark_edge_iff (l : p.level ≤ S.θ i) :
    MarkEdge_d D U V (E.val J) (E.point i) (E.point p.level) (E.point p.val) X Y ↔
      C.ThroughOld S V i p X Y := by
  constructor
  · rintro ⟨j,b,c,v,w,e,t,⟨_,u,a,h⟩,⟨_,m,d,k⟩,q,z⟩
    obtain ⟨j,rfl⟩ := E.points t.left.lt
    obtain ⟨f,hf,rf⟩ := r.get u
    obtain ⟨g,hg,rg⟩ := r.get m
    obtain rfl := rf.level_eq l a
    obtain rfl := rg.level_eq l d
    obtain rfl := rf.point_eq (p := p) l h
    obtain rfl := rg.point_eq (p := p) l k
    obtain ⟨e,s,b,rfl⟩ := C.decode_leg q
    exact ⟨j,E.point_lt.mp u.1,f,hf,g,hg,t,e,s,b,C.code_value e z⟩
  rintro ⟨j,ij,f,hf,g,hg,t,e,s,b,v⟩
  obtain ⟨_,u,rf⟩ := r.put ij hf
  obtain ⟨_,m,rg⟩ := r.put ij hg
  have l₀ : (f.point p).val ∈ C.native.L e.src := by
    rw [s,← f.point_level p l]
    exact (f.point p).mem
  refine ⟨_,_,_,_,_,C.code e,t,⟨_,u,rf.level _ l,rf.point p l⟩,
    ⟨_,m,rg.level _ l,rg.point p l⟩,?_,?_⟩
  · rw [← s,← b]
    exact C.leg_code e
  · rw [← v]
    exact C.rep_code e _ l₀

variable (ctx : LimitProjection E.zf D (E.val H) U V (E.val J) L₀ (E.val B))
include ctx

theorem supports_mark_iff (l : p.level ≤ S.θ i) :
    MarkBranch_d D U V (E.val J) (E.val B) (E.point i) (E.point p.level) (E.point p.val) X ↔
      C.SupportsMark S B V i p X := by
  constructor
  · intro h
    refine ⟨?_,fun x m => ⟨ctx.terminal (h.2.1 x m).1,(h.2.1 x m).1⟩,?_⟩
    · intro z
      obtain ⟨_,m,a⟩ := h.1 _ (E.point_mem z)
      obtain ⟨x,rfl⟩ := E.points (ctx.terminal (h.2.1 _ m).1)
      exact ⟨x,m,E.point_lt.mp a⟩
    intro x y m n a
    exact (r.mark_edge_iff l).mp (h.2.2 _ m _ n (E.point_lt.mpr a))
  intro h
  refine ⟨?_,fun x m => ⟨(h.2.1 x m).2,C.label_d.mpr p.mem⟩,?_⟩
  · intro z zb
    obtain ⟨z,rfl⟩ := E.points zb
    obtain ⟨x,m,a⟩ := h.1 z
    exact ⟨_,m,E.point_lt.mpr a⟩
  intro x m y n a
  obtain ⟨x,rfl⟩ := E.points (h.2.1 x m).1
  obtain ⟨y,rfl⟩ := E.points (h.2.1 y n).1
  exact (r.mark_edge_iff l).mpr (h.2.2 x y m n (E.point_lt.mp a))

theorem mark_supports_iff (l : p.level ≤ S.θ i) :
    MarkFamily_d D U V (E.val J) (E.val B) (E.point i) (E.point p.level) (E.point p.val) P ↔
      C.MarkSupports S B V i p P := by
  constructor
  · intro h
    refine ⟨fun _ m => (r.supports_mark_iff ctx l).mp (h.1 _ m),?_⟩
    intro X m Y n ne
    obtain ⟨_,a,_,b,xy,no⟩ := (h.2 X m Y n).resolve_left ne
    obtain ⟨x,rfl⟩ := E.points (ctx.terminal ((h.1 X m).2.1 _ a).1)
    obtain ⟨y,rfl⟩ := E.points (ctx.terminal ((h.1 Y n).2.1 _ b).1)
    exact ⟨x,y,a,b,E.point_lt.mp xy,fun t => no ((r.mark_edge_iff l).mpr t)⟩
  intro h
  refine ⟨fun _ m => (r.supports_mark_iff ctx l).mpr (h.1 _ m),?_⟩
  intro X m Y n
  by_cases e : X = Y
  · exact Or.inl e
  obtain ⟨_,_,a,b,xy,no⟩ := h.2 X m Y n e
  exact Or.inr ⟨_,a,_,b,E.point_lt.mpr xy,fun t => no ((r.mark_edge_iff l).mp t)⟩

theorem many_marks_iff (l : M.IsLimitOrdinal (E.val B)) :
    ManyMarks_d (pairs E.zf) D U V (E.val J) (E.val B) ↔
      ∃ (i : J.ToType) (p : Point C.native) (P : M.Domain), p.level < S.θ i ∧
        C.MarkSupports S B V i p P ∧ ¬ M.CardinalLessOrEqual (pairs E.zf) P (E.val B) := by
  constructor
  · rintro ⟨i,a,u,P,h,b⟩
    obtain ⟨_,m⟩ := large_nonempty E.zf b
    obtain ⟨_,t⟩ := l.2.1
    obtain ⟨_,n,_⟩ := (h.1 _ m).1 _ t
    obtain ⟨e,d⟩ := (h.1 _ m).2.1 _ n
    obtain ⟨i,rfl⟩ := E.points e.lt
    obtain ⟨a,rfl⟩ := E.points (ctx.original e)
    obtain ⟨x,hx,rfl⟩ := C.label_of_code d
    obtain ⟨_,_,c,o⟩ := ctx.early e
    have lt : a < S.θ i := E.point_lt.mp (r.width c ▸ o)
    exact ⟨i,⟨a,x,hx⟩,P,lt,(r.mark_supports_iff ctx (p := ⟨a,x,hx⟩) lt.le).mp h,b⟩
  rintro ⟨i,p,P,t,h,b⟩
  exact ⟨_,_,_,P,(r.mark_supports_iff ctx (p := p) t.le).mpr h,b⟩

end ReadsFamily
end Drawing

namespace Universe

variable {α β γ : Ordinal.{u}} {D U V L₁ : L.{u}.Domain}
variable {C : Drawing inner.coordinates D (inner.axis α) (inner.axis α)}
variable {S : Stages C.native α.ToType}

/-- The only size hypothesis on the supports is their internal size in L. -/
theorem of_marks_in_L (r : C.ReadsFamily (J := inner.axis α) U S.θ S.F)
    (ctx : AtTop innerZF (inner.val α) (inner.val β) D U V L₁)
    (h : RegularInL α) (s : SuccessorInL α β) (t : SuccessorInL β γ)
    (i : α.ToType) (p : Point C.native) (P : L.{u}.Domain) (l : p.level < S.θ i)
    (a : C.MarkSupports (J := inner.axis α) S (inner.axis β) V i p P)
    (b : ¬ L.CardinalLessOrEqual (pairs innerZF) P (inner.val β)) :
    NativeMorassTwo inner α β γ := by
  have ht := (successor_iff _ _).mpr s
  have m := (r.many_marks_iff (B := inner.axis β) ctx.toLimitProjection
    (h.base.next ht).2.lim).mpr ⟨i,p,P,l,a,b⟩
  obtain ⟨_,_,_,F,_,T,_,_,_,_,_,sys⟩ := ctx.complete h.base ht ((successor_iff _ _).mpr t) m
  exact (morass_two_iff h s t).mpr ⟨F,T,sys⟩

end Universe
end InfinitaryCombinatorics.Constructible
