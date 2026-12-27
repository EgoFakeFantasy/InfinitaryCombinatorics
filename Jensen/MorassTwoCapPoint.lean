import MorassTwoCapStages

/-! # The column collapse preserves literal labels

Compare a column read at x with the ordinary image of its representative.
Move both readings up the same rectangle. All smaller values on either
side occur after such a move. Internal ordinal induction then identifies
the two readings, including at the last point.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate CapPoint_d / morassTwoCapPoint_m (V H R x y v) in M :=
  ⟪∃ i u a, Rect_d(V,i,u,a,H,y,x) ∧ AtRow_d(R,x,i,u,v)⟫

structure CapPanel (Z : M.Models ZF) (D N U V H L θ R E W K : M.Domain) : Prop
    extends PanelLimit Z D N U V H L θ R E where
  cap : CapRows Z D N U V H W K

namespace CapPanel
variable (pan : CapPanel Z D N U V H L θ R E W K)
include pan

theoremₛ advance_point (p : Rect_d V i u a H y x) (r : AtRow_d R x i u v)
    (ij : M.mem i j) (jh : M.mem j H) :
    ∃ z b, Rect_d V j z b H y x ∧ AtRow_d R x j z v := by
  obtain ⟨z,b,⟨_,l,uz,ab⟩,q⟩ := pan.top.rect_chain pan.hl ij jh p
  obtain ⟨_,_,ci⟩ := pan.cap.st.cell (pan.cap.st.down jh ij)
  obtain ⟨_,_,cj⟩ := pan.cap.st.cell jh
  obtain ⟨_,f,d⟩ := pan.cap.put_full jh ci cj l
  have aa := (d.cap.1.fn.bound_l ab).1
  exact ⟨_,_,q,pan.follow p.right q.right f (d.level_map.level ab) r
    ((d.point_below aa (pan.source p.right r)).mpr uz)⟩

theoremₛ lift_smaller (p : CapPoint_d V H R x y v) (ry : M.mem r y) :
    ∃ s, M.mem s v ∧ CapPoint_d V H R x r s := by
  obtain ⟨_,_,_,d,h⟩ := p
  have yt := pan.terminal d.left
  obtain ⟨_,c⟩ := pan.last
  have rt := pan.target.transitive _ yt _ ry
  obtain ⟨_,ij,_,_,e⟩ := Ancestors_d.common pan.top pan.hl pan.lim d.right.lt
    (show Pt_d V H r from ⟨_,_,c,rt⟩) (show Pt_d V H y from ⟨_,_,c,yt⟩)
  obtain ⟨_,b,q,z⟩ := pan.advance_point d h ij e.left.lt
  have la := pan.source q.right z
  have bn := pan.original q.right
  obtain rfl := pan.top.uniq pan.hl e.right q.left
  have ab := (pan.top.rect_le pan.hl e).mpr ry
  have l := (pan.cap.rows.label bn).mpr (.inr
    (((pan.cap.rows.label bn).mp la).below (pan.low.ord.mem bn) ab))
  obtain ⟨_,u⟩ := pan.point q.right l
  refine ⟨_,(pan.strict (pan.terminal q.right) u z).mp ab,_,_,b,?_,u⟩
  obtain ⟨f,m,t,w⟩ := q
  exact ⟨f,m,pan.top.match_at pan.hl e ab m t,w⟩

theoremₛ read_smaller (p : CapPoint_d V H R x y v) (sv : M.mem s v) :
    ∃ r, M.mem r y ∧ CapPoint_d V H R x r s := by
  obtain ⟨_,_,_,d,h⟩ := p
  have xt := pan.terminal d.right
  obtain ⟨_,_,c⟩ := pan.get_row xt
  have sw := (pan.row_ord xt c).transitive _ (pan.target_mem xt c h) _ sv
  obtain ⟨_,_,u⟩ := pan.cover xt ⟨_,_,c,sw⟩
  obtain ⟨_,e,_⟩ := pan.site xt u
  obtain ⟨j,jh,ij,kj⟩ := higher Z pan.lim d.right.lt e.lt
  obtain ⟨_,_,q,z⟩ := pan.advance_point d h ij jh
  obtain ⟨w,t⟩ := pan.later xt u kj jh
  have wa := (pan.strict xt t z).mpr sv
  obtain ⟨_,_,cj,aw⟩ := (pan.top.pts pan.hl q.left).1
  have jw := pan.top.down pan.hl jh
  have u' := (pan.top.row jw cj).1.transitive _ aw _ wa
  obtain ⟨f,m,r,b₀⟩ := q
  obtain ⟨_,a₀⟩ := pan.top.get pan.hl m (show Pt_d V j w from ⟨_,_,cj,u'⟩)
  exact ⟨_,(pan.top.strict pan.hl m a₀ r).mp wa,_,_,_,⟨f,m,a₀,b₀⟩,t⟩

theoremₛ literal (p : Rect_d V i u a H y x) (r : AtRow_d R x i u v) : y = v := by
  obtainₛ X, read := ⟪y ∈ θ | ∃ v, CapPoint_d(V,H,R,x,y,v) ∧ ¬ Same_d(y,v)⟫
  exact same_position Z pan.target (CapPoint_d V H R x) read pan.lift_smaller
    pan.read_smaller (pan.terminal p.left) ⟨_,_,_,p,r⟩

theoremₛ endpoint (p : Edge_d V i a H x) : AtRow_d R x i a x := by
  obtain ⟨_,z⟩ := pan.point p ((pan.cap.rows.label (pan.original p)).mpr (.inl rfl))
  obtain ⟨f,m,e⟩ := p
  have rect : Rect_d V i a a H x x := ⟨f,m,e,e⟩
  exact (pan.literal rect z).symm ▸ z

end CapPanel

end InfinitaryCombinatorics.Jensen.MorassTwo
