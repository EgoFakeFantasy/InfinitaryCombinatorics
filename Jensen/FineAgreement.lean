import FineRestriction

/-! # Agreement below the accumulation index

Transfer the least fixed point, not just fixedness. For the two tail
tests involving a proper cut or a marked ordinal, compare the actual
images of the relevant subhulls. -/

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

theoremₛ Window.value (h : Window Z ω U B W u β p q b a e d s X V D R t m j) (ie : M.mem i e)
    (g : Value_d U B W u β p q b i x) : Value_d V D R t d m q b i x := by
  have xd := h.idx.before _ ie _ g
  obtain ⟨r,v,k,pr,w⟩ := h.i_rise ie
  obtain ⟨l,f,g⟩ := g
  obtain rfl := k.unique Z f
  exact ⟨v,w,h.cc.first pr xd g⟩

theoremₛ Window.value_iff (h : Window Z ω U B W u β p q b a e d s X V D R t m j) (ie : M.mem i e) :
    Value_d U B W u β p q b i x ↔ Value_d V D R t d m q b i x := by
  refine ⟨h.value ie,?_⟩
  intro l
  obtain ⟨y,g⟩ := h.ap.atIndex ie
  obtain rfl := l.unique h.critical (h.value ie g)
  exact g

theoremₛ Window.cap (h : Window Z ω U B W u β p q b a e d s X V D R t m j) (ie : M.mem i e)
    (c : Cap_d U B W u β p q b i Y) :
    ∃ T, Copies_d j Y T ∧ Cap_d V D R t d m q b i T := by
  obtain ⟨r,v,k,pr,w⟩ := h.i_rise ie
  have yx := h.cap_sub ie c
  obtain ⟨l,x,f,g,d'⟩ := c
  obtain rfl := k.unique Z f
  have xd := h.idx.before i ie x ⟨_,k,g⟩
  have fx := (h.cc.id.sub (h.cc.dl.1.transitive _ xd)).copy
  obtain ⟨T,cp,G⟩ := (h.cc.mirror pr).copy_hull Z fx h.cc.par h.cc.par d' yx
    h.cc.dst.base.shut (h.cc.dst.top.shut.mono pr.dst.1)
  exact ⟨T,cp,v,x,w,h.cc.first pr xd g,G⟩

theoremₛ Window.marked_iff (h : Window Z ω U B W u β p q b a e d s X V D R t m j) (ie : M.mem i e) :
    Marked_d U B W u β p q b i ↔ Marked_d V D R t d m q b i := by
  have edge (bu : M.mem β U) :=
    h.cc.mark (h.idx.keep.2.2.1 bu X ⟨s,d,h.rise,h.first,h.cc.hull⟩)
  constructor
  · intro g dv T c
    have bu := h.marker.mpr dv
    obtain ⟨Y,k⟩ := h.ap.cap ie
    obtain ⟨A,cp,f⟩ := h.cap ie k
    exact f.mono h.critical c (sub_id i) d ((cp.at_edge h.cc.sy.iso (edge bu)).mp (g bu Y k))
  · intro g bu Y k
    obtain ⟨T,cp,c⟩ := h.cap ie k
    exact (cp.at_edge h.cc.sy.iso (edge bu)).mpr (g (h.marker.mp bu) T c)

theoremₛ Window.passed_iff (h : Window Z ω U B W u β p q b a e d s X V D R t m j) (ie : M.mem i e)
    (zq : M.mem z q) : Passed_d U B W u p q i z ↔ Passed_d V D R t m q i z := by
  obtain ⟨n,f⟩ := above_ex Z q z
  obtain ⟨r,v,k,pr,w⟩ := h.q_rise zq f
  obtain ⟨r',v',k',pr',w'⟩ := h.i_rise ie
  constructor
  · intro old n' g a c l b'
    obtain rfl := Z.1.eq_of_same_members _ _ fun y => (f y).trans (g y).symm
    obtain rfl := w.unique Z l
    obtain rfl := w'.unique Z b'
    obtain ⟨Y,yx,_,u'⟩ := h.inner (h.cc.dl.1.transitive _ (h.ed _ ie))
      h.idx.above k' pr'.src.1
    exact pr.strict h.cc.sy pr' (old _ f _ _ k k') u' yx
  · intro old n' g a c l b'
    obtain rfl := Z.1.eq_of_same_members _ _ fun y => (f y).trans (g y).symm
    obtain rfl := k.unique Z l
    obtain rfl := k'.unique Z b'
    exact pr.reflect_strict h.cc.sy pr' (old _ f _ _ w w')

theoremₛ Window.ready_iff (h : Window Z ω U B W u β p q b a e d s X V D R t m j) (ie : M.mem i e)
    (zq : M.mem z q) : Ready_d U B W u β p q b i z ↔ Ready_d V D R t d m q b i z :=
  and_congr (h.passed_iff ie zq) (forall_congr' fun _ => imp_congr (h.value_iff ie) Iff.rfl)

theoremₛ Window.fast_iff (h : Window Z ω U B W u β p q b a e d s X V D R t m j) :
    Fast_d U B W u β p q b a i ↔ Fast_d V D R t d m q b e i := by
  constructor
  · exact fun g k ke ik y w => g k (h.drv.al.1.transitive e h.idx.keep.1 k ke) ik y
      ((h.value_iff ke).mpr w)
  · intro g k ka ik y w
    classical
    by_cases ke : M.mem k e
    · exact g k ke ik y (h.value ke w)
    exact h.idx.keep.2.1 k ka (sub_of_not_lt Z h.idx.el.1 (h.drv.al.1.mem ka) ke) y w

theoremₛ Window.keep_iff (h : Window Z ω U B W u β p q b a e d s X V D R t m j) (ie : M.mem i e) :
    Keep_d U B W u β p q b a i ↔ Keep_d V D R t d m q b e i := by
  have ia := h.drv.al.1.transitive e h.idx.keep.1 i ie
  exact and_congr ⟨fun _ => ie,fun _ => ia⟩ (and_congr h.fast_iff
    (and_congr (h.marked_iff ie) (forall_congr' fun _ => imp_congr_right fun zq => h.ready_iff ie zq)))

end InfinitaryCombinatorics.Jensen.Fine
