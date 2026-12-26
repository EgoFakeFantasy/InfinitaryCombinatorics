import MorassTwoLongTowers
import InfinitaryCombinatorics.Constructible.MorassTwoContinuous

/-! # Reading the successor and limit rules of a long tower

Requests refer to the original internal graph codes. The chosen
embedding, its critical level and its action on the entrance are
read on a single drawing. At a limit the lower arrow functions are
the same functions that occurred at earlier endpoints.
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
variable {J : E.Axis.{u}} {U κ N L j a m t : M.Domain}

namespace Drawing
variable {C : Drawing E D H θ} {S : Stages C.native J.ToType} {P : M.Domain}
variable {i k : J.ToType}

/-- The selected lower arrow, with its original code and point action. -/
def Entrance (C : Drawing E D H θ) (S : Stages C.native J.ToType)
    (P : M.Domain) (i k : J.ToType) : Prop :=
  ∃ x : H.ToType, ∃ e : Arrow C.native, e.src = x ∧ e.dst = S.θ i ∧
    Preferred_d P D (E.point i) (E.point (S.θ i)) (E.point x) (C.code e) ∧
    ∃ f ∈ S.F i k, f.RightAt x ∧
      ∀ p : Point C.native, p.level = x → e.Takes p (f.point p)

/-- At a limit the endpoint itself is the supremum of earlier endpoints.
Every physical arrow reaching it has already occurred lower down. -/
def DirectRow (C : Drawing E D H θ) (S : Stages C.native J.ToType) (k : J.ToType) : Prop :=
  (∀ i < k, S.θ i < S.θ k) ∧ (∀ x < S.θ k, ∃ i < k, x < S.θ i) ∧ S.DirectAt k ∧
    ∀ e : Arrow C.native, e.dst = S.θ k →
      ∃ t : Arrow C.native, t.src = e.src ∧ t.dst < S.θ k ∧ t.fn = e.fn

def RowRule (C : Drawing E D H θ) (S : Stages C.native J.ToType)
    (P : M.Domain) (k : J.ToType) : Prop :=
  (∀ i, LastBefore i k → C.Entrance S P i k) ∧
    ((∃ i, i < k) → (¬ ∃ i, LastBefore i k) → C.DirectRow S k)

namespace ReadsFamily
variable (r : C.ReadsFamily U S.θ S.F)
include r

theorem entrance_iff (ik : i < k) :
    EntranceAt_d P D U (E.point i) (E.point k) (E.point (S.θ i)) (E.point (S.θ k)) ↔
    C.Entrance S P i k := by
  constructor
  · rintro ⟨_,_,_,p,l,t⟩
    obtain ⟨x,_,rfl⟩ := E.below p.1.1
    obtain ⟨f,m,_,v,e,s,d,rfl,h⟩ := (r.prescribed_iff l p.1).mp t
    exact ⟨x,e,s,d,p,f,m,v,h⟩
  rintro ⟨x,e,s,d,p,f,m,v,h⟩
  obtain ⟨n,l,q⟩ := r.put ik m
  exact ⟨_,_,n,p,l,(r.prescribed_iff l p.1).mpr ⟨f,m,q,v,e,s,d,rfl,h⟩⟩

theorem direct_row_iff :
    DirectRow_d D U (E.point k) (E.point (S.θ k)) ↔ C.DirectRow S k := by
  obtain ⟨F,c⟩ := r.cell k
  have add : Append_d U (E.point k) U (E.point (S.θ k)) F :=
    Through_d.append (fun _ _ _ _ => Iff.rfl) r.table (E.point_mem k) c
  constructor
  · rintro ⟨⟨n,cof⟩,ends,h⟩
    refine ⟨?_,?_,(r.direct_iff add).mp ends,?_⟩
    · intro i ik
      obtain ⟨_,ci⟩ := r.cell i
      exact E.point_lt.mp (n _ (E.point_lt.mpr ik) _ _ ci)
    · intro x xk
      obtain ⟨_,l,_,_,ci,m⟩ := cof _ (E.point_lt.mpr xk)
      obtain ⟨i,ik,rfl⟩ := E.below l
      exact ⟨i,ik,E.point_lt.mp (r.width ci ▸ m)⟩
    intro e t
    have leg := C.leg_code e
    rw [t] at leg
    obtain ⟨_,l,g⟩ := h _ _ leg
    obtain ⟨y,yk,rfl⟩ := E.below l
    obtain ⟨d,s,rfl,w⟩ := C.decode_leg g
    exact ⟨d,s,yk,(code_eq_iff_fn_eq s).mp w.symm⟩
  rintro ⟨n,cof,h,q⟩
  refine ⟨⟨?_,?_⟩,(r.direct_iff add).mpr h,?_⟩
  · intro x xk a A ci
    obtain ⟨i,ik,rfl⟩ := E.below xk
    exact (r.width ci).symm ▸ E.point_lt.mpr (n _ ik)
  · intro x xk
    obtain ⟨y,yk,rfl⟩ := E.below xk
    obtain ⟨i,ik,m⟩ := cof _ yk
    obtain ⟨_,ci⟩ := r.cell i
    exact ⟨_,E.point_lt.mpr ik,_,_,ci,E.point_lt.mpr m⟩
  intro i f leg
  obtain ⟨x,_,rfl⟩ := E.below leg.1
  obtain ⟨e,rfl,d,rfl⟩ := C.decode_leg leg
  obtain ⟨g,s,l,w⟩ := q e d
  have z := C.leg_code g
  rw [s,(code_eq_iff_fn_eq s).mpr w] at z
  exact ⟨_,E.point_lt.mpr l,z⟩

theorem row_rule_iff :
    Respects_d P D U (E.point k) ↔ C.RowRule S P k := by
  constructor
  · intro h
    obtain ⟨_,c⟩ := r.cell k
    obtain ⟨s,d⟩ := h _ _ c
    constructor
    · intro i p
      obtain ⟨_,u⟩ := r.cell i
      exact (r.entrance_iff p.1).mp (s _ (E.point_lt.mpr p.1) (E.last.mpr p) _ _ u)
    rintro ⟨i,m⟩ v
    exact r.direct_row_iff.mp (d (E.point_limit m v))
  intro h a A c
  obtain rfl := r.width c
  constructor
  · intro x p s b B u
    obtain ⟨i,ik,rfl⟩ := E.below p
    obtain rfl := r.width u
    exact (r.entrance_iff ik).mpr (h.1 i (E.last.mp s))
  intro lim
  obtain ⟨_,m⟩ := lim.2.1
  obtain ⟨i,l,_⟩ := E.below m
  exact r.direct_row_iff.mpr (h.2 ⟨i,l⟩ (E.no_last lim))

end ReadsFamily
end Drawing
end InfinitaryCombinatorics.Constructible
