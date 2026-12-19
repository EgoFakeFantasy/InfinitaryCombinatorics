import FineWindow

/-! # Steering inside the collapsed hull

A reach below the cut at e is already computed using that cut. Its
generating hull lies inside X when its ordinal parameters lie below d.
Thus full reach at e descends, and strict bounds for earlier indices
and the finitely many parameters descend too. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C : M.Domain}

variable {Z : M.Models ZF}

theoremₛ Reach_d.restrict (h : Reach_d W u Y r) (su : M.MemberSubset s u)
    (rs : M.MemberSubset r s) : Reach_d W s Y r := by
  intro x
  constructor
  · intro xr
    obtain ⟨_,f,fu,onf,xf⟩ := (h x).mp xr
    exact ⟨rs _ xr,f,rs _ (h.hit fu onf),onf,xf⟩
  · rintro ⟨xs,f,fs,onf,xf⟩
    exact (h x).mpr ⟨su _ xs,f,su _ fs,onf,xf⟩

theoremₛ Window.inner (h : Window Z ω U B W u β p q b a e d s X V D R t m j)
    (id' : M.MemberSubset i d) (nd : M.MemberSubset n d)
    (g : Rise_d U B W u p n i r) (rs : M.MemberSubset r s) :
    ∃ Y, M.MemberSubset Y X ∧ Hull_d U B s i p n Y ∧ Reach_d W s Y r := by
  obtain ⟨Y,k,w⟩ := g
  have f := k.restrict Z h.su.1 (fun e eu on' => rs e (w.hit eu on'))
  have c := h.cc.hull.2.1
  exact ⟨Y,f.below h.cc.hull (sub_id _) (sub_comp id' c.1) c.2.1
    (sub_comp nd c.1),f,w.restrict h.su.1 rs⟩

theoremₛ Window.project (h : Window Z ω U B W u β p q b a e d s X V D R t m j)
    (id' : M.MemberSubset i d) (nd : M.MemberSubset n d)
    (g : Rise_d U B W u p n i r) (rs : M.MemberSubset r s) :
    ∃ v, Projects j W s R t r v ∧ Rise_d V D R t m n i v := by
  obtain ⟨Y,yx,k,w⟩ := h.inner id' nd g rs
  exact (h.cc.mirror (projects_all ..)).rise Z h.cc.sy h.cc.dst.base.shut h.cc.dst.top.shut
    (h.cc.id.sub id').copy h.cc.par (h.cc.id.sub nd).copy k yx w

theoremₛ Window.ed (h : Window Z ω U B W u β p q b a e d s X V D R t m j) : M.MemberSubset e d :=
  h.cc.dl.1.transitive _ h.idx.less

theoremₛ Window.wide (h : Window Z ω U B W u β p q b a e d s X V D R t m j) : Rise_d V D R t m q e t := by
  obtain ⟨v,pr,k⟩ := h.project h.ed h.idx.above h.rise (sub_id _)
  obtain rfl := pr.unique Z h.cc.sy (projects_all ..)
  exact k

theoremₛ Window.strict (h : Window Z ω U B W u β p q b a e d s X V D R t m j)
    (pr : Projects j W s R t r v) (rs : Earlier_d W s r) :
    Earlier_d R t v := by
  obtain ⟨Y,yx,_,w⟩ := h.inner h.ed h.idx.above h.rise (sub_id _)
  exact pr.strict h.cc.sy (projects_all ..) rs w yx

theoremₛ Window.small (h : Window Z ω U B W u β p q b a e d s X V D R t m j)
    (id' : M.MemberSubset i d) (nd : M.MemberSubset n d)
    (g : Rise_d U B W u p n i r) (rs : Earlier_d W s r) :
    ¬ Rise_d V D R t m n i t := by
  obtain ⟨v,pr,k⟩ := h.project id' nd g rs.1.1
  intro all
  obtain rfl := k.unique Z all
  obtain ⟨x,xt,nxt⟩ := (h.strict pr rs).2
  exact nxt xt

theoremₛ Window.q_cut (h : Window Z ω U B W u β p q b a e d s X V D R t m j) (zq : M.mem z q) (f : Above_d q z n)
    (k : Rise_d U B W u p n z r) : Earlier_d W s r :=
  (h.idx.keep.2.2.2 z zq).1 n f r s k h.rise

theoremₛ Window.q_rise (h : Window Z ω U B W u β p q b a e d s X V D R t m j) (zq : M.mem z q) (f : Above_d q z n) :
    ∃ r v, Rise_d U B W u p n z r ∧ Projects j W s R t r v ∧ Rise_d V D R t m n z v := by
  have nd : M.MemberSubset n d := fun y hy => h.idx.above y ((f y).mp hy).1
  have zd := h.cc.dl.1.transitive _ (h.idx.above z zq)
  obtain ⟨r,k⟩ := h.drv.toBasis.rise (h.drv.iu (h.drv.qb z zq)) h.drv.pu
    (sub_comp nd (sub_comp h.cc.db h.drv.bu))
  obtain ⟨v,pr,w⟩ := h.project zd nd k (h.q_cut zq f k).1.1
  exact ⟨r,v,k,pr,w⟩

theoremₛ Window.i_rise (h : Window Z ω U B W u β p q b a e d s X V D R t m j) (ie : M.mem i e) :
    ∃ r v, Rise_d U B W u p q i r ∧ Projects j W s R t r v ∧ Rise_d V D R t m q i v := by
  obtain ⟨r,g⟩ := h.drv.toBasis.rise (h.drv.iu (h.ap.ib ie)) h.drv.pu h.drv.qu
  have id' := h.cc.dl.1.transitive _ (h.ed _ ie)
  obtain ⟨v,pr,w⟩ := h.project id' h.idx.above g (h.idx.strict h.drv.toApproach ie g h.rise).1.1
  exact ⟨r,v,g,pr,w⟩

theoremₛ Window.guide (h : Window Z ω U B W u β p q b a e d s X V D R t m j) : Guide_d (pairs Z) ω V D R t d m q e := by
  refine ⟨h.idx.less,h.idx.el.2.2,⟨h.drv.guide.2.2.1.1,h.idx.above,?_,h.wide⟩,?_⟩
  · intro z zq
    refine ⟨sub_comp (h.drv.al.1.transitive _ h.idx.keep.1) (h.drv.pins z zq).1,?_⟩
    intro n f
    obtain ⟨r,_,k,_,_⟩ := h.q_rise zq f
    exact h.small (h.cc.dl.1.transitive _ (h.idx.above z zq))
      (fun y hy => h.idx.above _ ((f y).mp hy).1) k (h.q_cut zq f k)
  · intro i ie
    obtain ⟨r,_,k,_,_⟩ := h.i_rise ie
    exact h.small (h.cc.dl.1.transitive _ (h.ed _ ie)) h.idx.above k
      (h.idx.strict h.drv.toApproach ie k h.rise)

theoremₛ Window.lower (h : Window Z ω U B W u β p q b a e d s X V D R t m j) : Driver Z ω V D R t d m q b e :=
  ⟨h.guide.approach h.critical h.idx.el.2.1,h.guide,h.cc.gen⟩

end InfinitaryCombinatorics.Jensen.Fine
