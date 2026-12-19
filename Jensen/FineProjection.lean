import FineMatch

/-! # Projecting cuts onto a collapse

Projection can identify different cuts. A strict comparison survives
when the larger cut is reached by a subhull of the source. This is the
reason for the strict parameter test in the row definition. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f : M.Domain}

theoremₛ Sync.project (Z : M.Models ZF) (h : Sync X V j W s R t) (seg : Seg_d W s r) :
    ∃ v, Projects j W s R t r v := by
  obtainₛ v, d := ⟪f ∈ t | ∃ e ∈ r, Twin_d(j,e,f)⟫
  have edge {e f} (ft : M.mem f t) (k : Twin_d j e f) : M.mem e r ↔ M.mem f v := by
    refine ⟨fun er => (d f).mpr ⟨ft,e,er,k⟩,?_⟩
    intro fv
    obtain ⟨_,e',er,u⟩ := (d f).mp fv
    exact u.unique_left Z h.iso k ▸ er
  refine ⟨v,seg,⟨fun f fv => ((d f).mp fv).1,?_⟩,fun {_ _} _ ft => edge ft⟩
  intro b bv a at' ab
  obtain ⟨bt,y,yr,yb⟩ := (d b).mp bv
  obtain ⟨x,xs,xa⟩ := h.pull a at'
  exact (edge at' xa).mp (seg.2 y yr x xs
    ((h.cmp xs (seg.1 _ yr) at' bt xa yb).mpr ab))

theoremₛ Projects.unique (Z : M.Models ZF) (h : Sync X V j W s R t)
    (p : Projects j W s R t r v) (q : Projects j W s R t r b) : v = b := by
  apply Z.1.eq_of_same_members
  intro f
  have eq (ft : M.mem f t) : M.mem f v ↔ M.mem f b := by
    obtain ⟨e,es,k⟩ := h.pull f ft
    exact (p.edge es ft k).symm.trans (q.edge es ft k)
  exact ⟨fun fv => (eq (p.dst.1 _ fv)).mp fv,fun fb => (eq (q.dst.1 _ fb)).mpr fb⟩

theoremₛ Projects.mono (h : Sync X V j W s R t)
    (p : Projects j W s R t r v) (q : Projects j W s R t a b)
    (ra : M.MemberSubset r a) : M.MemberSubset v b := by
  intro f fv
  have ft := p.dst.1 _ fv
  obtain ⟨e,es,k⟩ := h.pull f ft
  exact (q.edge es ft k).mp (ra _ ((p.edge es ft k).mpr fv))

theoremₛ Sync.pull_pred (h : Sync X V j W s R t)
    (es : M.mem e s) (ft : M.mem f t) (k : Twin_d j e f)
    (u : Pred_d W s e r) (v' : Pred_d R t f v) :
    Projects j W s R t r v := by
  refine ⟨(u.earlier h.src es).1,(v'.earlier h.dst ft).1,?_⟩
  intro x y xs yt xy
  exact (u x).trans (((and_iff_right xs).trans ((h.cmp xs es yt ft xy k).trans
    (and_iff_right yt).symm)).trans (v' y).symm)

theoremₛ Sync.lift (Z : M.Models ZF) (h : Sync X V j W s R t)
    (old : Earlier_d R t v) :
    ∃ r, Earlier_d W s r ∧ Projects j W s R t r v := by
  obtain ⟨f,ft,p⟩ := old.pred Z h.dst
  obtain ⟨e,es,k⟩ := h.pull f ft
  obtain ⟨r,u⟩ := pred_ex Z W s e
  exact ⟨r,u.earlier h.src es,h.pull_pred es ft k u p⟩

theoremₛ Sync.reach (Z : M.Models ZF) (h : Sync X V j W s R t)
    (cp : Copies_d j Y T) (u : Reach_d W s Y r) (k : Reach_d R t T v) :
    Projects j W s R t r v := by
  refine ⟨u.seg h.src,k.seg h.dst,?_⟩
  intro e f es ft ef
  constructor
  · intro er
    obtain ⟨_,m,ms,onm,em⟩ := (u e).mp er
    obtain ⟨n,nt,mn⟩ := h.push m ms (onm.mono (cp.left h.iso))
    refine (k f).mpr ⟨ft,n,nt,(mn.on_iff h.iso cp).mp onm,?_⟩
    rcases em with eq|lt
    · subst m
      exact Or.inl (ef.unique Z h.iso mn)
    exact Or.inr ((h.cmp es ms ft nt ef mn).mp lt)
  · intro fv
    obtain ⟨_,n,nt,onn,fn'⟩ := (k f).mp fv
    obtain ⟨m,ms,mn⟩ := h.pull n nt
    refine (u e).mpr ⟨es,m,ms,(mn.on_iff h.iso cp).mpr onn,?_⟩
    rcases fn' with eq|lt
    · subst n
      exact Or.inl (ef.unique_left Z h.iso mn)
    exact Or.inr ((h.cmp es ms ft nt ef mn).mpr lt)

theoremₛ Projects.strict (h : Sync X V j W s R t)
    (p : Projects j W s R t r v) (q : Projects j W s R t a b)
    (old : Earlier_d W a r) (hit : Reach_d W s Y a) (sub : M.MemberSubset Y X) :
    Earlier_d R b v := by
  have vb := p.mono h q old.1.1
  refine ⟨p.dst.between q.dst.1 vb,?_⟩
  obtain ⟨e,ea,er⟩ := old.2
  obtain ⟨es,m,ms,onm,em⟩ := (hit e).mp ea
  obtain ⟨n,nt,mn⟩ := h.push m ms (onm.mono sub)
  refine ⟨n,(q.edge ms nt mn).mp (hit.hit ms onm),?_⟩
  intro nv
  have mr := (p.edge ms nt mn).mpr nv
  exact er (em.elim (fun eq => eq.symm ▸ mr) (p.src.2 m mr e es))

theoremₛ Projects.reflect_strict (h : Sync X V j W s R t)
    (p : Projects j W s R t r v) (q : Projects j W s R t a b)
    (old : Earlier_d R b v) : Earlier_d W a r := by
  obtain ⟨f,fb,fv⟩ := old.2
  have ft := q.dst.1 _ fb
  obtain ⟨e,es,k⟩ := h.pull f ft
  have ea := (q.edge es ft k).mpr fb
  have er : ¬ M.mem e r := fun er => fv ((p.edge es ft k).mp er)
  have ra := (p.src.compare h.src q.src).resolve_right (fun ar => er (ar _ ea))
  exact ⟨p.src.between q.src.1 ra,e,ea,er⟩

end InfinitaryCombinatorics.Jensen.Fine
