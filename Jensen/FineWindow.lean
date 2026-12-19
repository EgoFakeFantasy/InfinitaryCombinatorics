import FineCondensed

/-! # Condensation at a limit index

The source schedule u is cut back to the reach s at index e. For each
proper segment of the collapsed schedule and *every* internally finite
parameter set, we find cofinally many fixed points. This proves the
same-level part of minimality without assuming that the collapsed
parameters were the ones chosen at the smaller ordinal. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C : M.Domain}

structure Window (Z : M.Models ZF) (ω U B W u β p q b a e d s X V D R t m j : M.Domain) : Prop where
  drv : Driver Z ω U B W u β p q b a
  idx : Index U B W u β p q b a d e
  rise : Rise_d U B W u p q e s
  cc : Condensed Z ω U B W s β p X d V D R t m j
  marker : M.mem β U ↔ M.mem d V

variable {Z : M.Models ZF}

theoremₛ Window.ap (h : Window Z ω U B W u β p q b a e d s X V D R t m j) :
    Approach Z ω U B W u β p q b e :=
  h.drv.toApproach.initial h.idx.keep.1 h.idx.el

theoremₛ Window.peak (h : Window Z ω U B W u β p q b a e d s X V D R t m j) :
    Peak_d U B W u β p q b e d := h.ap.continuous h.idx.val

theoremₛ Window.su (h : Window Z ω U B W u β p q b a e d s X V D R t m j) : Seg_d W u s :=
  h.rise.seg h.drv.ord

theoremₛ Window.first (h : Window Z ω U B W u β p q b a e d s X V D R t m j) : First_d B s β p b d := by
  obtain ⟨_,k,g⟩ := h.idx.val
  obtain rfl := k.unique Z h.rise
  exact g

theoremₛ Window.bd (h : Window Z ω U B W u β p q b a e d s X V D R t m j) : M.mem b d := by
  obtain ⟨i,ie⟩ := h.idx.el.2.1
  obtain ⟨x,v⟩ := h.ap.atIndex ie
  have xd := h.idx.before i ie x v
  obtain ⟨_,_,f⟩ := v
  exact sub_lt Z (h.drv.bl.1.mem h.drv.th.1.1) f.2.1 xd h.cc.dl.1

theoremₛ Window.threshold (h : Window Z ω U B W u β p q b a e d s X V D R t m j) : Threshold_d D t d m b :=
  h.cc.threshold h.drv.bl.1 h.bd h.drv.th h.su.1 h.first.2.2.2

theoremₛ Window.cap_sub (h : Window Z ω U B W u β p q b a e d s X V D R t m j) (ie : M.mem i e)
    (k : Cap_d U B W u β p q b i Y) : M.MemberSubset Y X :=
  h.ap.below h.rise h.peak h.cc.hull ie k

/-- Make the fixed point large and the cap contain an entire finite set. -/
theoremₛ Window.captureAbove (h : Window Z ω U B W u β p q b a e d s X V D R t m j)
    (fin : Finite_d (pairs Z) ω n) (nx : M.MemberSubset n X) (zd : M.mem z d) :
    ∃ i, M.mem i e ∧ ∃ Y x, Cap_d U B W u β p q b i Y ∧ Value_d U B W u β p q b i x ∧
      M.MemberSubset n Y ∧ M.mem z x := by
  obtain ⟨l,le,T,g,nt⟩ := h.ap.capture h.peak h.rise h.cc.hull fin nx
  obtain ⟨k,ke,y,f,zy⟩ := (h.peak z).mp zd
  obtain ⟨i,ie,li,ki⟩ := max_ex Z h.idx.el.1 le ke
  obtain ⟨Y,c⟩ := h.ap.cap ie
  obtain ⟨x,v⟩ := h.ap.atIndex ie
  exact ⟨i,ie,Y,x,c,v,sub_comp nt (g.mono h.drv.toCritical c li),
    f.mono h.drv.toCritical v ki z zy⟩

theoremₛ Window.earlier_fixed (h : Window Z ω U B W u β p q b a e d s X V D R t m j)
    (old : Earlier_d W s r) (fin : Finite_d (pairs Z) ω n) (nx : M.MemberSubset n X)
    (zd : M.mem z d) : ∃ y, M.mem y d ∧ M.mem z y ∧ Fix_d B r β n y := by
  obtain ⟨l,le,T,x,g,f,nt,zx⟩ := h.captureAbove fin nx zd
  obtain ⟨k,ke,w,rk,rw⟩ := h.ap.past h.rise old
  obtain ⟨i,ie,li,ki⟩ := max_ex Z h.idx.el.1 le ke
  obtain ⟨Y,c⟩ := h.ap.cap ie
  obtain ⟨y,v⟩ := h.ap.atIndex ie
  have ny := sub_comp nt (g.mono h.drv.toCritical c li)
  obtain ⟨yy',sub⟩ := c.exact h.drv.toCritical v
  have yd := h.idx.before _ ie _ v
  have zy := f.mono h.drv.toCritical v li z zx
  obtain ⟨t',_,ri,_,hy⟩ := c
  have rt' := sub_comp rw.1.1 (rk.mono h.drv.ord ri ki)
  exact ⟨y,yd,zy,Y,⟨yy',ny,ny,hy.2.1.2.2.2.1,hy.2.1.2.2.2.2.mono rt'⟩,sub⟩

theoremₛ Window.abundant (h : Window Z ω U B W u β p q b a e d s X V D R t m j) (old : Earlier_d R t v)
    (fin : Finite_d (pairs Z) ω n) (nv : M.MemberSubset n V) :
    Abundant_d D v d n := by
  obtain ⟨r,rs,pr⟩ := h.cc.sy.lift Z old
  obtain ⟨A,cp⟩ := copy_back Z h.cc.sy.iso nv
  have fa := cp.finite_back Z h.drv.hw h.cc.sy.iso fin
  intro z zd
  obtain ⟨y,yd,zy,fix⟩ := h.earlier_fixed rs fa (cp.left h.cc.sy.iso) zd
  exact ⟨y,yd,(h.cc.dl.1.mem yd).transitive z zy,
    (h.cc.fixed pr (h.cc.dl.1.transitive _ yd) cp).mp fix⟩

theoremₛ Window.critical (h : Window Z ω U B W u β p q b a e d s X V D R t m j) :
    Critical Z ω V D R t d m b := by
  have fm := h.cc.par.finite Z h.drv.hw h.cc.sy.iso h.drv.fp
  exact ⟨h.cc.dst,h.cc.dl,h.cc.dv,h.cc.mv,fm,h.threshold,
    fun _ old => h.abundant old fm h.cc.mv⟩

end InfinitaryCombinatorics.Jensen.Fine
