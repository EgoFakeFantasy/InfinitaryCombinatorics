import FineGeneration

/-! # Minimality among all earlier levels

A lower carrier P is a member of the collapsed level. Include P in
the finite set pulled back into a sufficiently late cap. Its image
then enforces the entire schedule at P, including the last cut there.
This gives the simultaneous bounds needed for arbitrary lower-level
parameters. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G J H' : M.Domain}

variable {Z : M.Models ZF}

theoremₛ Window.bounded_set (h : Window Z ω U B W u β p q b a e d s X V D R t m j)
    (fin : Finite_d (pairs Z) ω n) (nv : M.MemberSubset n V) (zd : M.mem z d) :
    ∃ T x, M.MemberSubset T V ∧ Shut_d D T ∧ M.MemberSubset n T ∧
      M.mem x d ∧ M.mem z x ∧ M.MemberSubset x T ∧ ∀ y, M.mem y d → M.mem y T → M.mem y x := by
  obtain ⟨P,f⟩ := copy_back Z h.cc.sy.iso nv
  obtain ⟨i,ie,Y,x,k,g,py,zx⟩ := h.captureAbove (f.finite_back Z h.drv.hw h.cc.sy.iso fin)
    (f.left h.cc.sy.iso) zd
  obtain ⟨T,cp,cap⟩ := h.cap ie k
  obtain ⟨xt,ex⟩ := cap.exact h.critical (h.value ie g)
  obtain ⟨_,_,_,_,c⟩ := cap
  exact ⟨T,x,cp.right h.cc.sy.iso,c.2.1.2.2.2.1,(f.sub h.cc.sy.iso cp).mp py,
    h.idx.before i ie x g,zx,xt,ex⟩

theoremₛ Window.lower_levels (H : Hierarchy Z ω A) (h : Window Z ω U B W u β p q b a e d s X V D R t m j)
    (l : Level_d A V N D R F) : Lower_d (pairs Z) ω A d V := by
  rintro P pv ⟨_,G,J,L,E,g,par,y,fp,pp,loss⟩
  obtainₛ r, add := ⟪par ∪ {P}⟫
  have rv : M.MemberSubset r V := fun x xr => ((add x).mp xr).elim
    (fun xp => (H.good l).tr P pv _ (pp _ xp)) (fun eq => eq.symm ▸ pv)
  obtain ⟨T,x,tv,sh,rt,xd,yx,xt,sub⟩ := h.bounded_set
    (ZF.finite_insert_l (pairs Z) Z h.drv.hw fp add) rv loss.1
  have pt : M.MemberSubset par T := fun z hz => rt _ ((add z).mpr (Or.inl hz))
  have cl := H.down g l pv tv sh (rt _ ((add P).mpr (Or.inr rfl)))
  exact loss.2 x xd ((h.cc.dl.1.mem xd).transitive _ yx) ⟨T,⟨xt,pt,pt,cl⟩,sub⟩

theoremₛ Window.location (H : Hierarchy Z ω A) (h : Window Z ω U B W u β p q b a e d s X V D R t m j)
    (l : Level_d A V N D R F) (cut : Seg_d R F t) :
    Location_d (pairs Z) ω A d V N D R F t :=
  ⟨l,h.cc.dv,h.lower_levels H l,cut,⟨m,b,h.critical.fp,h.cc.mv,h.threshold.1⟩,
    fun _ old _ fin sub => h.abundant old fin sub⟩

/-- The canonical location is recomputed from the smaller ordinal.
No uniqueness of arbitrary collapse maps is needed. -/
theoremₛ Hierarchy.reflect (H : Hierarchy Z ω A)
    (loc : Location_d (pairs Z) ω A β U L B W E u)
    (std : Standard_d (pairs Z) ω U L B u β p)
    (drv : Driver Z ω U B W u β p q b a)
    (idx : Index U B W u β p q b a d e) (dl : M.IsLimitOrdinal d) :
    ∃ V N D R F t m, Location_d (pairs Z) ω A d V N D R F t ∧
      Standard_d (pairs Z) ω V N D t d m ∧ Driver Z ω V D R t d m q b e ∧
      ∃ s X j, Window Z ω U B W u β p q b a e d s X V D R t m j := by
  obtain ⟨s,X,su,rise,_,k,_,_⟩ := idx.cap drv
  have full := loc.2.2.2.1.trans su.1
  obtain ⟨V,N,D,R,F,t,j,l,_,cut,g⟩ := H.collapse loc.1 full k.1
    k.2.1.2.2.2.1 k.2.1.2.2.2.2
  have dst := H.good l
  obtain ⟨m,h⟩ := idx.window drv dl rise k (H.good loc.1).tr (dst.toBasis.cut cut.1)
    dst.tr g.sy g.base g.pull
  exact ⟨V,N,D,R,F,t,m,h.location H l cut,h.cc.standard g.order su.1.1 std,h.lower,s,X,j,h⟩

end InfinitaryCombinatorics.Jensen.Fine
