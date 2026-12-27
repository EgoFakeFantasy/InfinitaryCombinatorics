import MorassTwoReadingColumn

/-! # Descent of the reading columns

Read only continuous horizontal arrows. On passing to a later row the
image arrow again reads its minimum continuously, and a strict drop
moves the reading to a strictly smaller column at the same lower point.
Separation on the column set suffices, without a choice of ranks.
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


set_predicate ReadsThrough_d / morassTwoReadsThrough_m (D U p B i a d x f k) in M :=
  ⟪∀ m b y g v, rd_entry0_sat_l(k,y,p) → Leg_d(U,i,k,m) →
    SquareLeg_d(D,a,m,d,x,b,y,f,g) → RowFloor_d(B,k,v) → ∃ r, ReadsCut_d(g,r,v)⟫

set_predicate ReadingAt_d / morassTwoReadingAt_m (D V H B w z i r) in M :=
  ⟪∃ d x f s u, Rect_d(V,i,d,x,H,w,z) ∧ Leg_d(D,d,x,f) ∧
    rd_entry0_sat_l(i,s,r) ∧ ReadsCut_d(f,s,u) ∧ RowFloor_d(B,i,u)⟫

namespace FinalCut
variable (ctx : FinalCut Z D N U V H p B)
include ctx

theoremₛ descend_later (ln : M.IsLimitOrdinal N)
    (st : Stage Z V L) (hl : M.mem H L) (ap : Ancestors_d V H z p)
    (aq : Ancestors_d V H w q) (cr : Column_d D U q r)
    (ci : Cell_d U i a A) (rect : Rect_d V i d x H w z) (leg : Leg_d D d x f)
    (se : Rd_entry_d i s r) (cut : ReadsCut_d f s u) (h : RowFloor_d B i u)
    (more : ∀ k, M.mem i k → M.mem k H → ReadsThrough_d D U p B i a d x f k) :
    ∃ t, Column_d D U q t ∧ ColumnLt_d t r ∧
      ∃ k, M.mem i k ∧ ReadingAt_d D V H B w z k t := by
  obtain ⟨k,kh,v,o,h',step,vo⟩ := ctx.drop h.1
  obtain ⟨b,y,⟨l,map,db,xy⟩,rect'⟩ := st.rect_chain hl step.lt kh rect
  have ix := ap.hit st hl rect.right
  have ky := ap.hit st hl rect'.right
  obtain ⟨_,_,ci',xa⟩ := ctx.coordinate ix
  obtain ⟨rfl,_⟩ := ctx.up.1.eq (ctx.path.idx ix) ci ci'
  obtain ⟨c,C,ck,_⟩ := ctx.coordinate ky
  obtain ⟨m,mk,lm⟩ := (ctx.view.2.2 _ kh _ step.lt _ _ _ _ ci ck l).mp map
  have db' := lm.level db
  have xy' := lm.level xy
  have ih := ctx.path.idx ix
  have em := (ctx.up.row kh ck).map ci mk
  have frame : GapFrame Z D N a c m :=
    ⟨ctx.low,ln,ctx.bound _ ih _ _ ci,ctx.bound _ kh _ _ ck,em⟩
  have da : Le_d d a := .inr ((ctx.up.ord ih ci).transitive _ xa _ leg.1)
  obtain ⟨g,gk,img,_⟩ := em.fn.image (.inr xa) db' xy' leg
  have sq : SquareLeg_d D a m d x b y f g := ⟨.inr xa,leg,db',xy',img⟩
  obtain ⟨e,cut'⟩ := more _ step.lt kh _ _ _ _ _ ky mk sq h'
  obtain ⟨sl,ul⟩ := ctx.low.bounds (ctx.inside ix) leg cut.1
  obtain ⟨s',_,ss',_⟩ := em.fn.point da db' sl
  obtain ⟨o',_,uo,_⟩ := em.fn.point (.inr xa) xy' ul
  have eq := ctx.rise_eq (v := o') ⟨x,y,m,ix,ky,mk,xy',ul,uo⟩ step
  have es := (ctx.low.strict (ctx.inside ky) gk cut'.1
    (frame.lift_point sq cut.1 ss' uo)).mpr (eq.symm ▸ vo)
  have along : Along Z D N U V H q := ⟨ctx.toProjection,ctx.lim,aq.1⟩
  have kb := aq.hit st hl rect'.left
  have rise : Rise_d D U q i s k s' :=
    ⟨d,b,m,aq.hit st hl rect.left,kb,mk,db',sl,ss'⟩
  obtain ⟨t,ct,et⟩ := along.column ⟨_,kb,(ctx.low.bounds (ctx.inside ky) gk cut'.1).1⟩
  exact ⟨t,ct,⟨k,e,s',et,(cr.read se).mpr (along.after rise),es⟩,k,step.lt,
    b,y,g,e,v,rect',gk,et,cut',h'⟩

theoremₛ descend (ln : M.IsLimitOrdinal N) (good : GoodEntrances_d D U H)
    (st : Stage Z V L) (hl : M.mem H L) (ap : Ancestors_d V H z p)
    (aq : Ancestors_d V H w q) (cr : Column_d D U q r)
    (read : ReadingColumn_d D V H B w z r) :
    ∃ t, Column_d D U q t ∧ ReadingColumn_d D V H B w z t ∧ ColumnLt_d t r := by
  obtain ⟨i,d,x,f,s,u,rect,leg,se,cut,h⟩ := read
  have ix := ap.hit st hl rect.right
  obtain ⟨a,A,ci,xa⟩ := ctx.coordinate ix
  have more : ∀ k, M.mem i k → M.mem k H → ReadsThrough_d D U p B i a d x f k := by
    intro k ik kh m b y g v ky mk sq h'
    obtain ⟨c,C,ck⟩ := ctx.up.1.cell kh
    have em := (ctx.up.row kh ck).map ci mk
    have frame : GapFrame Z D N a c m :=
      ⟨ctx.low,ln,ctx.bound _ (ctx.path.idx ix) _ _ ci,ctx.bound _ kh _ _ ck,em⟩
    have up : UpperDiagram Z D N U H := ⟨ctx.low,ctx.ord,ctx.up,ctx.bound⟩
    have refl := up.reflective ln good kh _ ik _ _ _ ci mk x xa d b y f g
    exact frame.read_across sq (fun _ => refl _ sq) cut
      (ctx.interval h h' ix ky mk sq.2.2.2.1)
  obtain ⟨t,ct,lt,k,_,read'⟩ := ctx.descend_later ln st hl ap aq cr ci rect leg se cut h more
  exact ⟨t,ct,⟨k,read'⟩,lt⟩

theoremₛ below_bad (ln : M.IsLimitOrdinal N) (good : GoodEntrances_d D U H)
    (st : Stage Z V L) (hl : M.mem H L) (ap : Ancestors_d V H z p) (pos : M.mem t z) :
    ∃ w, M.mem w z ∧ BadColumn_d D U V H w := by
  obtain ⟨w,wz,reads⟩ := ctx.reading ln good st hl ap pos
  obtain ⟨_,rb⟩ := ctx.ne
  obtain ⟨_,_,entry⟩ := (ctx.col rb).2.1
  obtain ⟨_,ix⟩ := ctx.path.get (ctx.site_idx ((ctx.col rb).site entry))
  obtain ⟨_,_,cell,zw⟩ := (st.pts hl (ap.2 _ _ ix)).2
  obtain ⟨q,aq⟩ := Ancestors_d.make st hl ⟨_,_,cell,(st.row hl cell).1.transitive _ zw _ wz⟩
  have along : Along Z D N U V H q := ⟨ctx.toProjection,ctx.lim,aq.1⟩
  obtain ⟨Y,col⟩ := along.column_set
  obtainₛ X, test := ⟪r ∈ Y | ReadingColumn_d(D,V,H,B,w,z,r)⟫
  obtain ⟨r,cr,a⟩ := reads q aq
  refine ⟨w,wz,q,aq,?_⟩
  intro min
  obtain ⟨s,sx,least⟩ := min X (fun _ m => (col _).mp ((test _).mp m).1)
    ⟨r,(test _).mpr ⟨(col _).mpr cr,a⟩⟩
  obtain ⟨sy,h⟩ := (test _).mp sx
  obtain ⟨t,ct,b,lt⟩ := ctx.descend ln good st hl ap aq ((col _).mp sy) h
  exact least t ((test _).mpr ⟨(col _).mpr ct,b⟩) lt

end FinalCut

end InfinitaryCombinatorics.Jensen.MorassTwo
