import FineTail

/-! # Existence of the final segment

The finitely many parameter tests hold simultaneously by compactness.
Full reach and generation give the two other eventual conditions, so
the retained indices form a nonempty final segment. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U B W s t r β p q i j a b c X Y x y e z d C : M.Domain}

variable {Z : M.Models ZF}

private set_predicate ReadySet_d / readySet_m (U B W s β p q b i X) in M :=
  ⟪∀ z, z ∈ X ↔ z ∈ q ∧ Ready_d(U,B,W,s,β,p,q,b,i,z)⟫

theoremₛ Driver.simultaneous (H : Driver Z ω U B W s β p q b a) :
    ∃ i, M.mem i a ∧ ∀ z, M.mem z q → Ready_d U B W s β p q b i z := by
  obtainₛ P, pow := ⟪𝒫(q)⟫
  obtainₛ D, read := ⟪Y ∈ P | ∃ i ∈ a, ReadySet_d(U,B,W,s,β,p,q,b,i,Y)⟫
  have get i (ia : M.mem i a) : ∃ Y, M.mem Y D ∧ ReadySet_d U B W s β p q b i Y := by
    obtainₛ Y, sy := ⟪z ∈ q | Ready_d(U,B,W,s,β,p,q,b,i,z)⟫
    exact ⟨Y,(read Y).mpr ⟨(pow Y).mpr (fun z zy => ((sy z).mp zy).1),i,ia,sy⟩,sy⟩
  obtain ⟨o,oa⟩ := H.al.2.1
  have dir : Directed_d D := by
    refine ⟨(get o oa).imp fun _ d => d.1,?_⟩
    intro X xd Y yd
    obtain ⟨_,i,ia,h⟩ := (read X).mp xd
    obtain ⟨_,j,ja,g⟩ := (read Y).mp yd
    obtain ⟨k,ka,ik,jk⟩ := max_ex Z H.al.1 ia ja
    obtain ⟨V,vd,v⟩ := get k ka
    have step {l A} (la : M.mem l a) (lk : M.MemberSubset l k)
        (w : ReadySet_d U B W s β p q b l A) : M.MemberSubset A V := by
      intro z za
      obtain ⟨zq,r⟩ := (w z).mp za
      exact (v z).mpr ⟨zq,r.later H.toApproach la lk⟩
    exact ⟨V,vd,step ia ik h,step ja jk g⟩
  have cov : Covered_d D q := by
    intro z zq
    obtain ⟨i,ia,h⟩ := H.ready zq
    obtain ⟨Y,yd,e⟩ := get i ia
    exact ⟨Y,yd,(e z).mpr ⟨zq,h⟩⟩
  obtain ⟨Y,yd,qy⟩ := dir.compact Z H.hw H.guide.2.2.1.1 cov
  obtain ⟨_,i,ia,h⟩ := (read Y).mp yd
  exact ⟨i,ia,fun z zq => ((h z).mp (qy _ zq)).2⟩

theoremₛ Driver.mark (H : Driver Z ω U B W s β p q b a) :
    ∃ i, M.mem i a ∧ Marked_d U B W s β p q b i := by
  classical
  by_cases bu : M.mem β U
  · obtain ⟨i,ia,X,d,bx⟩ := H.toApproach.point H.peak H.wide H.gen bu
    exact ⟨i,ia,fun _ _ h => d.mono H.toCritical h (sub_id i) _ bx⟩
  exact H.al.2.1.imp fun _ ia => ⟨ia,fun y => (bu y).elim⟩

theoremₛ Driver.start (H : Driver Z ω U B W s β p q b a) :
    ∃ i, Keep_d U B W s β p q b a i := by
  obtain ⟨i,ia,h⟩ := H.simultaneous
  obtain ⟨j,ja,g⟩ := H.mark
  obtain ⟨l,la,x,v,ax⟩ := (H.peak a).mp H.ab
  obtain ⟨k,ka,ik,jk⟩ := max_ex Z H.al.1 ia ja
  obtain ⟨m,ma,km,lm⟩ := max_ex Z H.al.1 ka la
  refine ⟨m,ma,?_,g.later H.toApproach ja (sub_comp jk km),
    fun z zq => (h z zq).later H.toApproach ia (sub_comp ik km)⟩
  intro u ua mu y w
  exact v.mono H.toCritical w (sub_comp lm mu) u ((H.bl.1.mem v.mem).transitive _ ax _ ua)

theoremₛ row_ex (Z : M.Models ZF) (U B W s β p q b a : M.Domain) :
    ∃ C, Row_d U B W s β p q b a C := by
  obtainₛ C, read := ⟪x ∈ β | ∃ i, Keep_d(U,B,W,s,β,p,q,b,a,i) ∧
    Value_d(U,B,W,s,β,p,q,b,i,x)⟫
  refine ⟨C,fun x => ⟨fun xc => ((read x).mp xc).2,fun h => (read x).mpr ⟨?_,h⟩⟩⟩
  obtain ⟨_,_,v⟩ := h
  exact v.mem

theoremₛ Row_d.sub (h : Row_d U B W s β p q b a C) : M.MemberSubset C β := by
  intro x xc
  obtain ⟨_,_,v⟩ := (h x).mp xc
  exact v.mem

theoremₛ Row_d.unbounded (H : Driver Z ω U B W s β p q b a)
    (h : Row_d U B W s β p q b a C) (xb : M.mem x β) :
    ∃ y, M.mem y β ∧ M.mem y C ∧ M.mem x y := by
  obtain ⟨i,keep⟩ := H.start
  obtain ⟨j,ja,z,v,xz⟩ := (H.peak x).mp xb
  obtain ⟨k,ka,ik,jk⟩ := max_ex Z H.al.1 keep.1 ja
  obtain ⟨y,w⟩ := H.toApproach.atIndex ka
  exact ⟨y,w.mem,(h y).mpr ⟨k,keep.later H.toApproach ka ik,w⟩,v.mono H.toCritical w jk _ xz⟩

end InfinitaryCombinatorics.Jensen.Fine
