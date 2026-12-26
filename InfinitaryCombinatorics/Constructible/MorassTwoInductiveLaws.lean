import InfinitaryCombinatorics.Constructible.MorassTwoRecovery

/-! # Transfer of the two induction steps

The codability of bounded factors is used in the reverse direction of
the separation equivalence. The induction itself is separation and
foundation inside the model, including at externally ill-founded stages.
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

namespace Drawing.ReadsFamily
variable {C : Drawing E D H θ} {J : E.Axis.{u}} {U : M.Domain}
variable {S : Stages C.native J.ToType}
variable (B : C.ReadsFamily U S.θ S.F)
include B

theorem liftsAt_iff (k : J.ToType) : LiftsAt_d D U (E.point k) ↔ S.LiftsAt k := by
  constructor
  · intro law i ik f hf x l y e t ht
    obtain ⟨_,ci⟩ := B.cell i
    obtain ⟨_,ck⟩ := B.cell k
    obtain ⟨_,q,F⟩ := B.put ik hf
    obtain ⟨_,T⟩ := C.code_across ht
    have v := F.level x l.le
    rw [e] at v
    obtain ⟨_,_,_,s,r,p,u,z⟩ := law _ (E.point_lt.mpr ik) _ _ _ _ _ _ _ _ ci ck q
      (E.point_lt.mpr l) v (T.across_iff.mpr ht)
    obtain ⟨a,A,ha⟩ := C.read_across s
    obtain ⟨g,hg,G⟩ := B.get r
    have P := (F.cut l.le e).compose T p.fn u
    exact ⟨a,ha,g,hg,(A.vertical_iff G P).mp z⟩
  intro law v vk a A c N m x y t ci ck q l h r
  obtain ⟨i,ik,rfl⟩ := E.below vk
  obtain rfl := B.width ci
  obtain rfl := B.width ck
  obtain ⟨u,w,rfl⟩ := E.below l
  obtain ⟨f,hf,F⟩ := B.get q
  obtain rfl := F.level_eq w.le h
  obtain ⟨s,T,ht⟩ := C.read_across r
  obtain ⟨p,hp,g,hg,z⟩ := law ik hf w rfl ht
  obtain ⟨m,P⟩ := C.code_across hp
  obtain ⟨n,d,G⟩ := B.put ik hg
  obtain ⟨o,V,b⟩ := (F.cut w.le rfl).product T
  exact ⟨m,n,o,P.across_iff.mpr hp,d,V.embedding,b,(P.vertical_iff G V).mpr z⟩

theorem lifting : S.Lifting := by
  have all : ∀ k, M.mem k (E.val J) → LiftsAt_d D U k := by
    apply induction_lifts E.zf (E.ordinal J)
    intro k h ih
    obtain ⟨v,rfl⟩ := E.points h
    exact (B.liftsAt_iff v).mpr (S.lifts_step v fun i l =>
      (B.liftsAt_iff i).mp (ih _ (E.point_lt.mpr l)))
  exact ⟨fun k => (B.liftsAt_iff k).mp (all _ (E.point_mem k))⟩

theorem separatesAt_iff (k : J.ToType) :
    SeparatesAt_d D U (E.point k) ↔ S.SeparatesAt k := by
  constructor
  · intro law i f g x ik hf hg l y z e v u t ht
    obtain ⟨_,ci⟩ := B.cell i
    obtain ⟨_,ck⟩ := B.cell k
    obtain ⟨_,q,F⟩ := B.put ik hf
    obtain ⟨_,r,G⟩ := B.put ik hg
    obtain ⟨_,T⟩ := C.code_across ht
    have a := F.level x l.le
    have b := G.level x l.le
    rw [e] at a
    rw [v] at b
    obtain ⟨_,_,_,_,_,_,bb,ss,rr,p,m,w,d,n⟩ :=
      law _ (E.point_lt.mpr ik) _ _ _ _ _ _ _ _ _ _ ci ck q r (E.point_lt.mpr l)
        a b (E.point_lt.mpr u) (T.across_iff.mpr ht)
    obtain ⟨y',_,rfl⟩ := E.below bb.1
    obtain ⟨B',V⟩ := C.read_embedding bb.2.1
    obtain ⟨s,L,hs⟩ := C.read_across ss
    obtain ⟨r,R,hr⟩ := C.read_across rr
    have P := V.compose R p.fn m
    have W := (F.cut l.le e).compose T w.fn n
    exact ⟨y',B',(B.bounded_iff ik V).mp bb,s,hs,r,hr,(L.vertical_iff P W).mp d⟩
  intro law v vk a A c N m n x y z t ci ck q r l h e d w
  obtain ⟨i,ik,rfl⟩ := E.below vk
  obtain rfl := B.width ci
  obtain rfl := B.width ck
  obtain ⟨u,ux,rfl⟩ := E.below l
  obtain ⟨f,hf,F⟩ := B.get q
  obtain ⟨g,hg,G⟩ := B.get r
  obtain rfl := F.level_eq ux.le h
  obtain rfl := G.level_eq ux.le e
  obtain ⟨t',T,ht⟩ := C.read_across w
  obtain ⟨y',b,hb,s,hs,r',hr,m'⟩ := law ik hf hg ux rfl rfl (E.point_lt.mp d) ht
  obtain ⟨j,V⟩ := B.code_bounded ik hb
  obtain ⟨l,L⟩ := C.code_across hs
  obtain ⟨o,R⟩ := C.code_across hr
  obtain ⟨p,P,a⟩ := V.product R
  obtain ⟨q,Q,u⟩ := (F.cut ux.le rfl).product T
  exact ⟨E.point y',j,l,o,p,q,(B.bounded_iff ik V).mpr hb,L.across_iff.mpr hs,
    R.across_iff.mpr hr,P.embedding,a,Q.embedding,(L.vertical_iff P Q).mpr m',u⟩

theorem separation : S.Separation := by
  let _ := B.lifting
  have all : ∀ k, M.mem k (E.val J) → SeparatesAt_d D U k := by
    apply induction_separates E.zf (E.ordinal J)
    intro k h ih
    obtain ⟨v,rfl⟩ := E.points h
    exact (B.separatesAt_iff v).mpr (S.separates_step v fun i l =>
      (B.separatesAt_iff i).mp (ih _ (E.point_lt.mpr l)))
  exact ⟨fun k => (B.separatesAt_iff k).mp (all _ (E.point_mem k))⟩

end Drawing.ReadsFamily
end InfinitaryCombinatorics.Constructible
