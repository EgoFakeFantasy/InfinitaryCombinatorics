import InfinitaryCombinatorics.Constructible.MorassTwoEntranceGaps

/-! # Reading a whole installed entrance

The readout keeps the codes of the right branch and of its pivot.
Every preceding left branch sees that pivot. Every incoming arrow
is mapped by actual horizontal composition.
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
variable {J : E.Axis.{u}} {U X t n : M.Domain}
variable {C : Drawing E D H θ} {S : Stages C.native J.ToType}
variable {j k l : J.ToType} {i : H.ToType}

def ReadsEntrance (C : Drawing E D H θ) (U : M.Domain) (S : Stages C.native J.ToType)
    (j k l : J.ToType) (i : H.ToType) (X t n : M.Domain) : Prop :=
  Leg_d U (E.point k) (E.point l) n ∧
    ∃ f ∈ S.F k l, C.Reads n f ∧ f.RightAt i ∧
      ∃ e : Arrow C.native, e.src = i ∧ e.dst = S.θ k ∧ t = C.code e ∧
        (∀ z, M.mem z X ↔ ∃ x ∈ e.gaps, z = E.point x) ∧ f.Pivot e ∧
        ∀ g ∈ S.F j k, g.FixedBelow (S.θ j) →
          (g.thenMap f).Pivot e ∧ ∀ r : Arrow C.native, ∀ h : r.dst = e.src,
            (g.thenMap f).arrow r = r.thenMap e h

theorem ReadsFamily.installed_iff (rep : C.ReadsFamily U S.θ S.F)
    (jk : j < k) (ia : i < S.θ j) :
    (Installed_d D U (E.point j) (E.point k) (E.point l) (E.point (S.θ j))
      (E.point (S.θ k)) (E.point (S.θ l)) (E.point i) t n ∧ ExactCuts_d X t) ↔
      C.ReadsEntrance U S j k l i X t n := by
  constructor
  · rintro ⟨⟨leg,m,rt,first,_⟩,gaps⟩
    obtain ⟨f,h,read,right,e,hi,hk,rfl,act⟩ := (rep.prescribed_iff m leg).mp ⟨rt,first⟩
    have pivot : f.Pivot e := by
      refine ⟨(hi.trans_lt right.lt).le,?_,?_,?_⟩
      · rw [hi,right.jump,hk]
      · rw [hi]
        exact right.fixed
      exact fun p hp => act p (hp.trans hi)
    refine ⟨m,f,h,read,right,e,hi,hk,rfl,(C.exact_cuts_iff e _).mp gaps,pivot,?_⟩
    intro g _ fixed
    have full := pivot.prepend (hi.trans_lt ia) fixed
    exact ⟨full,fun r l => full.incoming r l⟩
  rintro ⟨m,f,h,read,right,e,hi,hk,rfl,gaps,piv,_⟩
  have leg := C.leg_code e
  rw [hi,hk] at leg
  obtain ⟨rt,first⟩ := (rep.prescribed_iff m leg).mpr
    ⟨f,h,read,right,e,hi,hk,rfl,fun _ hp => piv.first _ (hp.trans hi.symm)⟩
  obtain ⟨_,cj⟩ := rep.cell j
  obtain ⟨_,cl⟩ := rep.cell l
  obtain ⟨_,ck⟩ := rep.cell k
  have row := rep.write.row (E.point_mem l) cl
  have left := rep.upper.spans _ (E.point_mem k) _ (E.point_lt.mpr jk) _ _ _ _ cj ck
  exact ⟨⟨leg,m,rt,first,row.common_entrance C.rows.stage (E.point_mem _) (E.point_lt.mpr jk)
    m.1 cj left m rt (E.point_lt.mpr ia) leg first⟩,(C.exact_cuts_iff e _).mpr gaps⟩

end Drawing
end InfinitaryCombinatorics.Constructible
