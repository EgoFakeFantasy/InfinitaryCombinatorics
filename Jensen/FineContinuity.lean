import FineReach

/-! # Continuity of the reached cut

At a limit seed every active instruction already has its entire finite
support in a smaller hull. In particular there is no jump in the
downward closure of the active instructions. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U B W s t r β p q i j a b c X Y x y e : M.Domain}

variable {Z : M.Models ZF}

theoremₛ Hull_d.seed_mono (h : Hull_d U B s i p q X) (g : Hull_d U B s j p q Y)
    (ij : M.MemberSubset i j) : M.MemberSubset X Y :=
  h.below g (sub_id _) (sub_comp ij g.2.1.1) g.2.1.2.1 g.2.1.2.2.1

theoremₛ Basis.initial_capture (H : Basis Z ω U B W s) (al : M.IsLimitOrdinal a)
    (h : Hull_d U B s a p q X) (fin : Finite_d (pairs Z) ω t) (sub : M.MemberSubset t X) :
    ∃ i, M.mem i a ∧ ∃ Y, Hull_d U B s i p q Y ∧ M.MemberSubset t Y := by
  obtainₛ P, pow := ⟪𝒫(U)⟫
  obtainₛ D, read := ⟪Y ∈ P | ∃ i ∈ a, Hull_d(U,B,s,i,p,q,Y)⟫
  have get i (ia : M.mem i a) : ∃ Y, M.mem Y D ∧ Hull_d U B s i p q Y := by
    obtain ⟨Y,g⟩ := H.hull (sub_comp (al.1.transitive i ia) (sub_comp h.2.1.1 h.1))
      (sub_comp h.2.1.2.1 h.1) (sub_comp h.2.1.2.2.1 h.1)
    exact ⟨Y,(read Y).mpr ⟨(pow Y).mpr g.1,i,ia,g⟩,g⟩
  obtain ⟨o,oa⟩ := al.2.1
  obtain ⟨V,vd,cv⟩ := get o oa
  have dir : Directed_d D := by
    refine ⟨⟨V,vd⟩,?_⟩
    intro Y yd L ld
    obtain ⟨_,i,ia,f⟩ := (read Y).mp yd
    obtain ⟨_,j,ja,g⟩ := (read L).mp ld
    rcases al.1.compare_eq_l Z.1 ia ja with e|ij|ji
    · subst j
      exact ⟨L,ld,f.seed_mono g (sub_id _),sub_id _⟩
    · exact ⟨L,ld,f.seed_mono g ((al.1.mem ja).transitive _ ij),sub_id _⟩
    · exact ⟨Y,yd,sub_id _,g.seed_mono f ((al.1.mem ia).transitive _ ji)⟩
  have cov : Covered_d D a := by
    intro i ia
    obtain ⟨j,ja,ij⟩ := al.2.2 i ia
    obtain ⟨Y,yd,g⟩ := get j ja
    exact ⟨Y,yd,g.2.1.1 _ ij⟩
  have cl Y (yd : M.mem Y D) : Shut_d B Y ∧ Shut_d s Y := by
    obtain ⟨_,_,_,f⟩ := (read Y).mp yd
    exact f.2.1.2.2.2
  obtain ⟨Y,yd,ty⟩ := h.capture Z H.hw H.base H.top dir cov
    (fun u hu => ⟨V,vd,cv.2.1.2.1 u hu⟩) (fun u hu => ⟨V,vd,cv.2.1.2.2.1 u hu⟩)
    (fun Y yd => (cl Y yd).1) (enforced_of_all fun Y yd => (cl Y yd).2) fin sub
  obtain ⟨_,i,ia,g⟩ := (read Y).mp yd
  exact ⟨i,ia,Y,g,ty⟩

theoremₛ Basis.initial_point (H : Basis Z ω U B W s) (al : M.IsLimitOrdinal a)
    (h : Hull_d U B s a p q X) (xx : M.mem x X) :
    ∃ i, M.mem i a ∧ ∃ Y, Hull_d U B s i p q Y ∧ M.mem x Y := by
  obtainₛ E, empty := ⟪∅[M]⟫
  obtainₛ T, add := ⟪E ∪ {x}⟫
  have fin := ZF.finite_insert_l (pairs Z) Z H.hw
    (ZF.finite_empty_l (pairs Z) Z H.hw empty) add
  obtain ⟨i,ia,Y,g,sub⟩ := H.initial_capture al h fin (fun y hy =>
    ((add y).mp hy).elim (fun he => (empty y he).elim) (fun eq => eq.symm ▸ xx))
  exact ⟨i,ia,Y,g,sub x ((add x).mpr (Or.inr rfl))⟩

theoremₛ Basis.limit_reach (H : Basis Z ω U B W s) (al : M.IsLimitOrdinal a)
    (h : Rise_d U B W s p q a t) (et : M.mem e t) :
    ∃ i, M.mem i a ∧ ∃ r, Rise_d U B W s p q i r ∧ M.mem e r := by
  obtain ⟨X,hx,re⟩ := h
  obtain ⟨es,f,fs,⟨m,n,rule,mx⟩,ef⟩ := (re e).mp et
  obtain ⟨i,ia,Y,g,my⟩ := H.initial_capture al hx (H.top.read fs rule).2.2.1 mx
  obtain ⟨r,ry⟩ := reach_ex Z W s Y
  exact ⟨i,ia,r,⟨Y,g,ry⟩,(ry e).mpr ⟨es,f,fs,⟨m,n,rule,my⟩,ef⟩⟩

end InfinitaryCombinatorics.Jensen.Fine
