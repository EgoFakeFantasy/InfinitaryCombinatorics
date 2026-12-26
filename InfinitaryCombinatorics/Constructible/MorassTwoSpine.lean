import InfinitaryCombinatorics.Constructible.MorassTwoCentre

/-! # A single represented club and its arrow table

The two directions compare all entries of the given model codes.
They do not turn an arbitrary external choice of arrows into a set
of the model.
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
variable {C : Drawing E D H θ}
variable {J : E.Axis.{u}} {U : M.Domain} {S : Stages C.native J.ToType}
variable {i j k : J.ToType} {ρ : J.ToType → H.ToType}
variable {K Q : M.Domain} {B : Set J.ToType} {e : B → Arrow C.native}

structure ReadsSpine (C : Drawing E D H θ) (K Q : M.Domain)
    (B : Set J.ToType) (e : B → Arrow C.native) : Prop where
  cuts : ∀ x, M.mem x K ↔ ∃ i : B, x = E.point i.val
  arrows : ∀ x y, Rd_entry_d x y Q ↔ ∃ i : B, x = E.point i.val ∧ y = C.code (e i)

theorem ReadsSpine.mem (h : C.ReadsSpine K Q B e) : M.mem (E.point i) K ↔ i ∈ B := by
  rw [h.cuts]
  exact ⟨fun ⟨j,u⟩ => (E.point_inj u).symm ▸ j.property,fun p => ⟨⟨i,p⟩,rfl⟩⟩

namespace ReadsFamily
variable (r : C.ReadsFamily U S.θ S.F) (d : ∀ i, E.point (ρ i) = E.point i)
include r d

theorem read_spine (p : Spine_d D U (E.point k) K Q) :
    ∃ B : Set J.ToType, ∃ e : B → Arrow C.native,
      C.ReadsSpine K Q B e ∧ S.Spine ρ k B e := by
  let B : Set J.ToType := {i | M.mem (E.point i) K}
  have get (i : B) : ∃ t : Arrow C.native, S.Centre ρ i k t ∧
      Rd_entry_d (E.point i.val) (C.code t) Q ∧
      ∀ u, Rd_entry_d (E.point i.val) u Q → C.code t = u := by
    obtain ⟨_,_,l,h,s⟩ := p.2.1 _ i.property
    obtain ⟨t,m,rfl⟩ := r.read_centre d h.1
    exact ⟨t,m,l,s⟩
  choose e w using get
  have rd (i : B) := (w i).2.1
  have cuts {x} (m : M.mem x K) : ∃ i : B, x = E.point i.val := by
    obtain ⟨i,_,rfl⟩ := E.below (p.1.1.1 _ m)
    exact ⟨⟨i,m⟩,rfl⟩
  refine ⟨B,e,⟨fun _ => ⟨cuts,?_⟩,?_⟩,⟨?_,?_,fun i =>
    (r.jump_iff d).mp (p.2.1 _ i.property).1,fun i => (w i).1,?_,?_,?_⟩⟩
  · rintro ⟨i,rfl⟩
    exact i.property
  · intro x y
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := cuts (p.2.2.1 _ _ h)
      exact ⟨i,rfl,((w i).2.2 _ h).symm⟩
    rintro ⟨i,rfl,rfl⟩
    exact rd i
  · intro i ik
    obtain ⟨_,m,l⟩ := p.1.2 _ (E.point_lt.mpr ik)
    obtain ⟨j,rfl⟩ := cuts m
    exact ⟨j.val,j.property,E.point_lt.mp l⟩
  · rintro i ik ⟨j,ji,m⟩ cof
    refine p.1.1.2 _ (E.point_lt.mpr ik) ⟨⟨_,E.point_lt.mpr ji,m⟩,?_⟩
    intro x xi
    obtain ⟨u,l,rfl⟩ := E.below xi
    obtain ⟨v,vi,uv,t⟩ := cof _ l
    exact ⟨_,E.point_lt.mpr vi,E.point_lt.mpr uv,t⟩
  · intro i j ij
    obtain ⟨_,c,h⟩ := p.2.2.2.1 _ _ _ _ (E.point_lt.mpr (show i.val < j.val from ij)) (rd i) (rd j)
    obtain ⟨t,m,rfl⟩ := r.read_centre d c
    have l := m.dst.trans (w j).1.src.symm
    exact ⟨t,m,l,(C.code_product l ((w i).1.src.trans m.src.symm)
      ((w i).1.dst.trans (w j).1.dst.symm)).mp h⟩
  · intro t l
    have f := C.leg_code t
    rw [l,d] at f
    obtain ⟨_,m,h⟩ := p.2.2.2.2.1 _ _ f
    obtain ⟨j,jk,rfl⟩ := E.below m
    refine ⟨j,jk,?_⟩
    intro i ji
    obtain ⟨_,a,b⟩ := h _ _ (E.point_lt.mpr ji) (rd i)
    rw [← d i.val] at a
    obtain ⟨g,s,z,rfl⟩ := C.decode_leg a
    have eq := z.trans (w i).1.src.symm
    exact ⟨g,eq,(C.code_product eq s.symm (l.trans (w i).1.dst.symm)).mp b⟩
  intro y m
  have l := C.label_d.mpr m
  rw [d] at l
  obtain ⟨_,mjk,h⟩ := p.2.2.2.2.2 _ l
  obtain ⟨j,jk,rfl⟩ := E.below mjk
  refine ⟨j,jk,?_⟩
  intro i ji
  obtain ⟨_,a⟩ := h _ _ (E.point_lt.mpr ji) (rd i)
  obtain ⟨x,n,rfl,v⟩ := C.code_pair (e i) a
  exact ⟨x,n,E.point_inj v.symm⟩

theorem write_spine (t : C.ReadsSpine K Q B e) (p : S.Spine ρ k B e) :
    Spine_d D U (E.point k) K Q := by
  have rd (i : B) : Rd_entry_d (E.point i.val) (C.code (e i)) Q :=
    (t.arrows _ _).mpr ⟨i,rfl,rfl⟩
  have cut (i : B) : M.mem (E.point i.val) K := t.mem.mpr i.property
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_,?_,?_,?_,?_⟩
  · intro z m
    obtain ⟨i,rfl⟩ := (t.cuts _).mp m
    exact E.point_lt.mpr (p.jump i).lt
  · rintro z zk ⟨⟨_,m,h⟩,cof⟩
    obtain ⟨i,ik,rfl⟩ := E.below zk
    obtain ⟨j,ji,rfl⟩ := E.below m
    refine t.mem.mpr (p.closed i ik ⟨j,ji,t.mem.mp h⟩ ?_)
    intro x xi
    obtain ⟨_,l,a,b⟩ := cof _ (E.point_lt.mpr xi)
    obtain ⟨u,w,rfl⟩ := E.below l
    exact ⟨u,w,E.point_lt.mp a,t.mem.mp b⟩
  · intro z zk
    obtain ⟨i,ik,rfl⟩ := E.below zk
    obtain ⟨j,m,l⟩ := p.unbounded i ik
    exact ⟨_,t.mem.mpr m,E.point_lt.mpr l⟩
  · intro z m
    obtain ⟨i,rfl⟩ := (t.cuts _).mp m
    refine ⟨(r.jump_iff d).mpr (p.jump i),_,rd i,
      (r.write_centre d (p.centre i)).centred r.upper (E.point_mem k),?_⟩
    intro u q
    obtain ⟨j,h,rfl⟩ := (t.arrows _ _).mp q
    obtain rfl : i = j := Subtype.ext (E.point_inj h)
    rfl
  · intro z m h
    obtain ⟨i,rfl,_⟩ := (t.arrows _ _).mp h
    exact cut i
  · intro x y a b l h q
    obtain ⟨i,rfl,rfl⟩ := (t.arrows _ _).mp h
    obtain ⟨j,rfl,rfl⟩ := (t.arrows _ _).mp q
    obtain ⟨u,v,w,eq⟩ := p.triangle i j (E.point_lt.mp l)
    exact ⟨_,r.write_centre d v,(C.code_product w ((p.centre i).src.trans v.src.symm)
      ((p.centre i).dst.trans (p.centre j).dst.symm)).mpr eq⟩
  · intro z a l
    rw [← d k] at l
    obtain ⟨x,_,rfl⟩ := E.below l.1
    obtain ⟨g,s,b,rfl⟩ := C.decode_leg l
    obtain ⟨j,jk,w⟩ := p.factors g b
    refine ⟨_,E.point_lt.mpr jk,?_⟩
    intro y m jy q
    obtain ⟨i,rfl,rfl⟩ := (t.arrows _ _).mp q
    obtain ⟨u,v,eq⟩ := w i (E.point_lt.mp jy)
    have gu : g.src = u.src := by rw [eq]; rfl
    have leg := C.leg_code u
    rw [← gu,s,v,(p.centre i).src,d] at leg
    exact ⟨_,leg,(C.code_product v gu (b.trans (p.centre i).dst.symm)).mpr eq⟩
  intro y l
  rw [← d k] at l
  obtain ⟨z,m,rfl⟩ := C.label_of_code l
  obtain ⟨j,jk,w⟩ := p.points _ m
  refine ⟨_,E.point_lt.mpr jk,?_⟩
  intro x u jx q
  obtain ⟨i,rfl,rfl⟩ := (t.arrows _ _).mp q
  obtain ⟨a,h,rfl⟩ := w i (E.point_lt.mp jx)
  exact ⟨_,C.rep_code _ a h⟩

theorem spine_iff : Spine_d D U (E.point k) K Q ↔
    ∃ B : Set J.ToType, ∃ e : B → Arrow C.native,
      C.ReadsSpine K Q B e ∧ S.Spine ρ k B e :=
  ⟨r.read_spine d,fun ⟨_,_,h,p⟩ => r.write_spine d h p⟩

theorem spine {w : M.Domain} (base : Base E.zf w (E.point k))
    (high : ρ k < S.θ k) (low : ∀ i < k, S.θ i < ρ k) :
    ∃ K Q, ∃ B : Set J.ToType, ∃ e : B → Arrow C.native,
      C.ReadsSpine K Q B e ∧ S.Spine ρ k B e := by
  obtain ⟨A,c⟩ := r.cell k
  have ctx : HighRow E.zf w (E.point k) D (E.val H) U (E.val J) (E.point (S.θ k)) A := by
    refine ⟨base,r.upper,E.point_mem k,c,by rw [← d k]; exact E.point_lt.mpr high,?_⟩
    intro z zk b B ci
    obtain ⟨i,ik,rfl⟩ := E.below zk
    rw [r.width ci,← d k]
    exact E.point_lt.mpr (low i ik)
  obtain ⟨K,Q,p⟩ := ctx.spine
  exact ⟨_,_,r.read_spine d p⟩

end ReadsFamily
end Drawing

namespace Universe
variable {α : Ordinal.{u}} {D U : L.{u}.Domain}
variable {A T J : inner.coordinates.Axis.{u}} {k : J.ToType}
variable {C : Drawing inner.coordinates D A T} {S : Stages C.native J.ToType}
variable {ρ : J.ToType → A.ToType}

theorem spine_in_L (h : RegularInL α) (r : C.ReadsFamily U S.θ S.F)
    (d : ∀ i, inner.coordinates.point (ρ i) = inner.coordinates.point i)
    (hk : inner.coordinates.point k = inner.val α)
    (high : ρ k < S.θ k) (low : ∀ i < k, S.θ i < ρ k) :
    ∃ K Q, ∃ B : Set J.ToType, ∃ e : B → Arrow C.native,
      C.ReadsSpine K Q B e ∧ S.Spine ρ k B e :=
  r.spine d (hk.symm ▸ h.base) high low

end Universe
end InfinitaryCombinatorics.Constructible
