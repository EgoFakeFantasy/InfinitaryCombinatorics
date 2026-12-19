import MorassGates

/-! # Moving a limit map to a later row

Changing the upper path is possible as soon as the old endpoint lies
in its closed prefix. This supplies a single prefix for two maps.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ View_d.raise (r : View_d D h P T w i f j q g)
    (ctx : Numbered Z D h P T w) (mt : M.mem t P)
    (jk : M.mem j k) (kb : Rd_entry_d k b q) (s : Shadow_d D q t k b) :
    ∃ l, View_d D h P T w i f k t l := by
  have hq := ctx.path r.mq
  have kh := hq.idx kb
  obtain ⟨a,ja⟩ := hq.get r.jh
  obtain ⟨m,mf,ab⟩ := hq.edge jk ja kb
  obtain ⟨l,ml,c⟩ := ctx.compose kh r.map mf
  refine ⟨l,kh,mt,ml,r.2.2.2.1,?_⟩
  intro x y xy
  obtain ⟨z,p,xz,d,py⟩ := r.read xy
  have hp := ctx.path (ctx.member py)
  obtain ⟨v,kv⟩ := hp.get kh
  exact ⟨v,p,c _ _ _ xz (d.lift ctx.toStage hq ja kv kb mf ab),
    (d.later ctx.toStage hp hq jk kv).chain s ctx.toStage hq (ctx.path mt),py⟩

theoremₛ View_d.move (r : View_d D h P T w i f j q g)
    (ctx : Numbered Z D h P T w) (kh : M.mem k h) (jk : M.mem j k) :
    ∃ l, View_d D h P T w i f k q l := by
  obtain ⟨_,m⟩ := (ctx.path r.mq).get kh
  exact r.raise ctx r.mq jk m (self_shadow _ m)

theoremₛ View_d.hit (r : View_d D h P T w i f j q g)
    (ctx : Numbered Z D h P T w) (xy : Rd_entry_d x y f)
    (py : Rd_entry_d p y T) : Rd_entry_d i x p := by
  obtain ⟨_,_,e,s,m⟩ := r.read xy
  obtain rfl := ctx.inj m py
  have hp := ctx.path (ctx.member m)
  obtain ⟨a,ia⟩ := hp.get (ctx.down r.jh r.map.1)
  exact ctx.uniq r.jh (hp.edge r.map.1 ia s.entry) ⟨_,r.map,e⟩ ▸ ia

theoremₛ Gate_d.prefix (r : Gate_d D h P T w i f)
    (ctx : Numbered Z D h P T w) (xy : Rd_entry_d x y f)
    (qy : Rd_entry_d q y T) (s : Shadow_d D p q i a) (pb : Rd_entry_d p b T) :
    Rd_entry_d a b f := by
  obtain ⟨j,t,g,v⟩ := r
  obtain ⟨_,_,e,d,m⟩ := v.read xy
  obtain rfl := ctx.inj m qy
  have hp := ctx.path (ctx.member pb)
  have hq := ctx.path (ctx.member m)
  obtain ⟨l,jl⟩ := hp.get v.jh
  exact v.val ctx ⟨l,p,s.lift ctx.toStage hq (v.hit ctx xy m) jl d.entry v.map e,
    (s.later ctx.toStage hp hq v.map.1 jl).chain d ctx.toStage hq (ctx.path v.mq),pb⟩

theoremₛ View_d.through (r : View_d D h P T w i f j q g)
    (ctx : Numbered Z D h P T w) (l : Gate_d D h P T w j t)
    (_ja : Rd_entry_d j a q) (qb : Rd_entry_d q b T) (ab : Rd_entry_d a b t) :
    Product_d g t f := by
  intro x z y xz zy
  obtain ⟨_,_,c,fn⟩ := r.2.2.2.1
  obtain ⟨_,_,u⟩ := fn.2.1 x (ctx.point (ctx.down r.jh r.map.1) c (ctx.bounds r.jh r.map xz).1)
  obtain ⟨_,_,e,s,pv⟩ := r.read u
  obtain rfl := ctx.value r.jh r.map xz e
  obtain ⟨_,_,d⟩ := ctx.cell r.jh
  have v := l.prefix ctx ab qb s pv
  exact (l.arrow ctx d).eq v zy ▸ u

theoremₛ View_d.align (r : View_d D h P T w i f j p u)
    (s : View_d D h P T w i g l q v) (ctx : Numbered Z D h P T w)
    (pq : UnderPath_d D p q) :
    ∃ k a b, View_d D h P T w i f k q a ∧ View_d D h P T w i g k q b := by
  have hp := ctx.path r.mq
  obtain ⟨n,nh,d⟩ := pq.eventual ctx.toLimit hp (ctx.path s.mq)
  obtain ⟨m,mh,nm,jm⟩ := ctx.above nh r.jh
  obtain ⟨k,kh,mk,lk⟩ := ctx.above mh s.jh
  obtain ⟨x,kx⟩ := hp.get kh
  obtain ⟨a,fv⟩ := r.raise ctx s.mq (ctx.earlier kh mk jm) kx (d k x (ctx.earlier kh mk nm) kx)
  obtain ⟨b,gv⟩ := s.move ctx kh lk
  exact ⟨k,a,b,fv,gv⟩

end InfinitaryCombinatorics.Jensen.Morass
