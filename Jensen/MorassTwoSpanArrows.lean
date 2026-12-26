import MorassTwoSpanLimit

/-! # Lifting every lower arrow at an upper limit

Refine a witness from arrow covering beyond the requested source.
Its domain level must be the old endpoint, and its target level the
intermediate endpoint. First use the corresponding old left branch,
then the common upper map. Naturality gives precisely the requested
map on the endpoint.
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


theoremₛ Left_d.post_fixed (p : Left_d D a b t f) (fix : FixesThrough_d D a g)
    (st : Stage Z D N) (bn : M.mem b N) (cn : M.mem c N) (ef : Embedding_d D a b f)
    (eg : Embedding_d D b c g) (image : Image_d g a b t e)
    (leg : Leg_d D a c e) (prod : Vertical_d D a f g h) : Left_d D a c e h := by
  have oa := st.ord.mem (st.down cn leg.1)
  refine ⟨leg,⟨?_,?_,?_⟩,?_⟩
  · exact fun _ l => prod.1 _ _ _ (.inr l) (p.2.1.1 _ l) (fix.1 _ (.inr l))
  · exact fun _ l _ lab => prod.2.1 _ _ _ _ _ (.inr l) lab (p.2.1.1 _ l)
      (p.2.1.2.1 _ l _ lab) (fix.2.1 _ _ (.inr l) lab)
  · intro j ja i r ir
    exact prod.2.2 _ _ _ _ _ _ _ (.inr ja) ir
      (p.2.1.1 _ (oa.transitive _ ja _ ir.1)) (p.2.1.1 _ ja)
      (p.2.1.2.2 _ ja _ _ ir) (fix.2.2 _ _ _ (.inr ja) ir)
  intro x z lab xz
  obtain ⟨y,xy⟩ := st.get bn p.1 lab
  have ly := (st.bounds bn p.1 xy).2
  obtain ⟨v,_,yv,_⟩ := eg.fn.point (.inl rfl) eg.2.1.1 ly
  have xv := eg.2.2.2 _ _ _ _ _ _ _ _ (.inl rfl) p.1 xy image (fix.2.1 _ _ (.inl rfl) lab) yv
  obtain rfl := st.value cn leg xv xz
  exact prod.2.1 _ _ _ _ _ (.inl rfl) lab ef.2.1.1 (p.2.2 _ _ lab xy) yv

namespace SpanLimit
variable (ctx : SpanLimit Z D N U H k c C)
include ctx

/-- The last factor of an incoming map can be chosen above any
prescribed stage. -/
theoremₛ later (ik : M.mem i k) (cr : Cell_d U r x X) (l : Leg_d U r k f) :
    ∃ j b B g p, M.mem i j ∧ Cell_d U j b B ∧ Leg_d U j k g ∧ Through D x b c f p g := by
  obtain ⟨j,jk,ij,rj⟩ := higher Z ctx.top.lim ik l.1
  obtain ⟨b,B,cj⟩ := ctx.top.stages.1.cell (ctx.below jk)
  obtain ⟨p,g,m,q,prod⟩ := (ctx.row.triple rj jk cr).2 _ l
  exact ⟨j,b,B,g,p,ij,cj,q,ctx.top.lift cr cj l m q prod⟩

theoremₛ grows (ik : M.mem i k) (ci : Cell_d U i a A) : M.mem a c := by
  obtain ⟨x,xc⟩ := (ctx.top.stages.2 _ ctx.top.mem _ _ ctx.top.cell).2.1
  obtain ⟨_,_,_,_,_,cr,f,_⟩ := (ctx.row.limit ctx.top.lim).2.1 _ xc
  obtain ⟨_,_,_,_,_,ij,cj,g,l⟩ := ctx.later ik cr f
  have ab := (ctx.prev _ g.1 _ ij _ _ _ _ ci cj).1
  obtain ⟨_,_,e,_⟩ := l.last.fn.level (.inr ab)
  have ob := ctx.top.stages.ord (ctx.below g.1) cj
  exact (l.last.not_lower Z ob ctx.oc ab e).inside ctx.oc (l.last.lt ab e)

theoremₛ lift_arrow (ik : M.mem i k) (ci : Cell_d U i a A) (leg : Leg_d D a c e) :
    ∃ h, Leg_d U i k h ∧ Left_d D a c e h := by
  obtain ⟨_,_,_,_,_,x,y,t,cr,f,r⟩ :=
    (ctx.row.limit ctx.top.lim).2.2.2 _ _ _ (.inl rfl) leg
  obtain ⟨j,b,B,g,_,ij,cj,q,l⟩ := ctx.later ik cr f
  obtain ⟨u,v,d,vb,w,ua,vc,p⟩ := l.arrow ⟨x,y,t,r⟩
  have left := ctx.prev _ q.1 _ ij _ _ _ _ ci cj
  rcases vb with rfl|vb
  · obtain ⟨eq,fix⟩ := ctx.old cj q w.1 left.1 ua
    subst u
    obtain ⟨m,jm,pm⟩ := left.2 _ w
    obtain ⟨h,n,mul⟩ := (ctx.row.triple ij q.1 ci).1 _ _ jm q
    have em := (ctx.top.stages.row (ctx.below q.1) cj).map ci jm
    exact ⟨h,n,pm.post_fixed fix ctx.st (ctx.bound _ (ctx.below q.1) _ _ cj)
      (ctx.bound _ ctx.top.mem _ _ ctx.top.cell)
      em l.last p leg mul⟩
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) c (l.last.lt vb vc)).elim

theoremₛ lefts (ik : M.mem i k) (ci : Cell_d U i a A) : Lefts_d D U i k a c :=
  ⟨ctx.grows ik ci,fun _ => ctx.lift_arrow ik ci⟩

end SpanLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
