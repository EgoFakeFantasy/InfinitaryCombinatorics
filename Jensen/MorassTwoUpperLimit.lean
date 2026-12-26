import MorassTwoUpperCommon

/-! # The last transition at a continuous upper limit

Strict levels are covered by the inclusions. At the endpoint,
factor a given lower arrow through an old upper width and use the
left embedding indexed by the second factor. This gives surjectivity
on arrows, including arrows whose codomain is the new top.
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


theoremₛ Left_d.image_product (l : Left_d D a b f m) (r : Embedding_d D a b m)
    (st : Stage Z D N) (bn : M.mem b N)
    (p : Leg_d D i a e) (q : Leg_d D i b t) (pr : Product_d e f t) :
    Image_d m i a e t := by
  have ia := l.2.1.1 _ p.1
  have an' := st.down bn l.1.1
  obtain ⟨g,ng,h,_⟩ := r.fn.image (.inl rfl) ia r.2.1.1 p
  obtain ⟨_,_,ci⟩ := st.cell (st.down bn q.1)
  obtain ⟨_,_,cb⟩ := st.cell bn
  have eq := graph_eq Z (st.arrow bn ci cb q).fn (st.arrow bn ci cb ng).fn
    (fun x y z xy xz => by
      obtain ⟨w,xw,wy⟩ := st.mid bn p l.1 q pr xy
      obtain ⟨u,v⟩ := st.bounds an' p xw
      exact st.value bn ng (r.2.2.2 _ _ _ _ _ _ _ _ (.inl rfl) p xw h
        (l.2.1.2.1 _ p.1 _ u) (l.2.2 _ _ v wy)) xz)
  exact eq.symm ▸ h

namespace DirectUpper
variable (ctx : DirectUpper Z D N U H θ W K C)
include ctx

variable (read : ∀ i g, Rd_entry_d i g F ↔ DirectMap_d D U K C H θ i g)
variable (add : Append_d U H T θ F)
include read add

theoremₛ incoming : Leg_d T i H f ↔ DirectMap_d D U K C H θ i f := by
  constructor
  · rintro ⟨_,_,_,c,e⟩
    obtain ⟨rfl,rfl⟩ := (add.2 _ _).mp c
    exact (read _ _).mp e
  exact fun h => ⟨ctx.idx h,θ,F,add.last,(read _ _).mpr h⟩

theoremₛ levels : LevelUnion_d T H θ := by
  intro y yt
  obtain ⟨i,ih,a,A,ci,ya⟩ := ctx.cofinal.2 _ yt
  obtain ⟨m,r,n⟩ := ctx.inclusion ih ci
  exact ⟨i,ih,a,A,m,(add.1 _ ih _ _).mpr ci,(ctx.incoming read add).mpr r,y,ya,n.2.1 _ ya⟩

theoremₛ points : PointUnion_d D T H θ := by
  rintro y v (rfl|yt) lab
  · obtain ⟨i,ih⟩ := ctx.lim.2.1
    obtain ⟨a,A,ci⟩ := ctx.old.1.cell ih
    obtain ⟨x,e,l,p⟩ := ctx.stage.reaches ctx.tn _ (ctx.small ih ci) _ lab
    obtain ⟨m,r,n⟩ := ctx.left ih ci l
    have u := (ctx.stage.bounds ctx.tn l p).1
    exact ⟨i,ih,a,A,m,a,x,(add.1 _ ih _ _).mpr ci,(ctx.incoming read add).mpr r,
      .inl rfl,u,(ctx.map ci r).2.1.1,n.2.2 _ _ u p⟩
  obtain ⟨i,ih,a,A,ci,ya⟩ := ctx.cofinal.2 _ yt
  obtain ⟨m,r,n⟩ := ctx.inclusion ih ci
  exact ⟨i,ih,a,A,m,y,v,(add.1 _ ih _ _).mpr ci,(ctx.incoming read add).mpr r,
    .inr ya,lab,n.2.1 _ ya,n.2.2.1 _ _ (.inr ya) lab⟩

theoremₛ arrows : ArrowUnion_d D T H θ := by
  rintro x y e (rfl|yt) leg
  · obtain ⟨i,ih,a,A,ci,xa⟩ := ctx.cofinal.2 _ leg.1
    obtain ⟨p,q,lp,lq,pr⟩ := ctx.stage.factor ctx.tn xa (ctx.small ih ci) leg
    obtain ⟨m,r,n⟩ := ctx.left ih ci lq
    have em := ctx.map ci r
    exact ⟨i,ih,a,A,m,x,a,p,(add.1 _ ih _ _).mpr ci,(ctx.incoming read add).mpr r,
      .inl rfl,lp,n.2.1.1 _ xa,em.2.1.1,n.image_product em ctx.stage ctx.tn lp leg pr⟩
  obtain ⟨i,ih,a,A,ci,ya⟩ := ctx.cofinal.2 _ yt
  obtain ⟨m,r,n⟩ := ctx.inclusion ih ci
  have xa := (ctx.old.ord ih ci).transitive _ ya _ leg.1
  exact ⟨i,ih,a,A,m,x,y,e,(add.1 _ ih _ _).mpr ci,(ctx.incoming read add).mpr r,
    .inr ya,leg,n.2.1 _ xa,n.2.1 _ ya,n.2.2.2 _ _ _ (.inr ya) leg⟩

theoremₛ transition : Transition_d D T H θ := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i ih a A f ci leg
    exact ctx.map ((add.1 _ ih _ _).mp ci) ((ctx.incoming read add).mp leg)
  · intro j jh i ij a A ci
    have c := (add.1 _ (ctx.down jh ij) _ _).mp ci
    constructor
    · intro f g p q
      obtain ⟨r,t,v⟩ := ctx.pre c ((UpperAppend.before add jh).mp p)
        ((ctx.incoming read add).mp q)
      exact ⟨r,(ctx.incoming read add).mpr t,v⟩
    intro r p
    obtain ⟨f,g,s,t,v⟩ := ctx.factor c ij jh ((ctx.incoming read add).mp p)
    exact ⟨f,g,(UpperAppend.before add jh).mpr s,(ctx.incoming read add).mpr t,v⟩
  · exact fun _ _ _ _ _ step => (succ_nonlimit Z step ctx.lim).elim
  intro _
  refine ⟨?_,ctx.levels read add,ctx.points read add,ctx.arrows read add⟩
  intro i ih a A f g ci lf lg
  obtain ⟨k,kh,ik,t,x,y,p,u,v,z⟩ := ctx.joint ((add.1 _ ih _ _).mp ci)
    ((ctx.incoming read add).mp lf) ((ctx.incoming read add).mp lg)
  exact ⟨k,kh,ik,t,x,y,(ctx.incoming read add).mpr p,
    (UpperAppend.before add kh).mpr u,(UpperAppend.before add kh).mpr v,z⟩

theoremₛ stages (next : M.SuccessorOf L H) : Stages_d D T L := by
  obtain ⟨i,ih⟩ := ctx.lim.2.1
  obtain ⟨a,_,c⟩ := ctx.old.1.cell ih
  exact UpperAppend.stages Z add ctx.lim.1 ctx.old next ctx.ot ⟨a,ctx.small ih c⟩
    (ctx.transition read add)

theoremₛ spans_new (next : M.SuccessorOf L H) : Spans_d D T L := by
  intro j jl i ij a A b B ci cj
  rcases pred_cases Z next jl with rfl|jh
  · obtain ⟨rfl,rfl⟩ := (add.2 _ _).mp cj
    have c := (add.1 _ ij _ _).mp ci
    refine ⟨ctx.small ij c,?_⟩
    intro e leg
    obtain ⟨m,p,q⟩ := ctx.left ij c leg
    exact ⟨m,(ctx.incoming read add).mpr p,q⟩
  exact ctx.spans.before ctx.lim.1 add jh ij ci cj

end DirectUpper

end InfinitaryCombinatorics.Jensen.MorassTwo
