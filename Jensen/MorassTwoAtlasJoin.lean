import MorassTwoSourceAtlas

/-! # Common lower factors in a directed atlas

A limit target need not have a limit representative in the first
piece seeing the two arrows. When its representative is a successor,
insert one more level between the predecessor image and the target.
The resulting gap in the transition map has a common suffix.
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


set_predicate LowerJoin_d / morassTwoLowerJoin_m (D i j e d) in M :=
  ⟪∃ k t p q, Leg_d(D,k,j,t) ∧ Leg_d(D,i,k,p) ∧ Leg_d(D,i,k,q) ∧
    Product_d(p,t,e) ∧ Product_d(q,t,d)⟫

theoremₛ LowerJoin_d.at_cell (h : LowerJoin_d D i j e d) (oh : M.IsOrdinal H)
    (tab : Morass.Table_d D H) (jh : M.mem j H) (cj : Cell_d D j w B) :
    Morass.Join_d D i j B e d := by
  obtain ⟨k,t,p,q,⟨kj,_,_,c,l⟩,⟨ik,_,_,u,r⟩,⟨_,_,_,v,s⟩,a',b'⟩ := h
  obtain ⟨rfl,rfl⟩ := tab.eq jh cj c
  obtain ⟨rfl,rfl⟩ := tab.eq (oh.transitive _ jh _ kj) u v
  exact ⟨k,kj,ik,_,_,t,p,q,u,l,r,s,a',b'⟩

theoremₛ LowerJoin_d.map (h : LowerJoin_d D i j e d) (em : Embedding_d D a b f)
    (oa : M.IsOrdinal a) (ja : Le_d j a) (ix : Level_d f i x) (jy : Level_d f j y)
    (l : Leg_d D i j e) (n : Leg_d D i j d)
    (u : Image_d f i j e g) (v : Image_d f i j d m) : LowerJoin_d D x y g m := by
  obtain ⟨k,t,p,q,leg,p',q',ab,cd⟩ := h
  have ka : Le_d k a := .inr (ja.below oa leg.1)
  obtain ⟨z,_,kz,_⟩ := em.fn.level ka
  obtain ⟨_,w,o',_⟩ := em.fn.image ja kz jy leg
  obtain ⟨_,r,s',_⟩ := em.fn.image ka ix kz p'
  obtain ⟨_,r',s'',_⟩ := em.fn.image ka ix kz q'
  exact ⟨z,_,_,_,w,r,r',
    em.2.2.1 _ _ _ _ _ _ _ _ _ ja p' leg l ab s' o' u,
    em.2.2.1 _ _ _ _ _ _ _ _ _ ja q' leg n cd s'' o' v⟩

theoremₛ Suffix_d.join (p : Suffix_d D f j k y t)
    (l : Leg_d D i j e) (n : Leg_d D i j d) (ix : Level_d f i x)
    (u : Image_d f i j e g) (v : Image_d f i j d m) : LowerJoin_d D x y g m := by
  obtain ⟨_,s,b'⟩ := p.2.2 _ _ _ _ l ix u
  obtain ⟨_,r,a'⟩ := p.2.2 _ _ _ _ n ix v
  exact ⟨k,t,_,_,p.1,s,r,b',a'⟩

theoremₛ lower_join (st : Stage Z D N) (jn : M.mem j N) (lim : M.IsLimitOrdinal j)
    (l : Leg_d D i j e) (n : Leg_d D i j d) : LowerJoin_d D i j e d := by
  obtain ⟨_,_,c⟩ := st.cell jn
  obtain ⟨k,kj,ik,_,_,t,p,q,ck,b',p',q',r,s⟩ :=
    (st.row jn c).directed lim l.1 (st.entry jn c l) (st.entry jn c n)
  exact ⟨k,t,p,q,⟨kj,_,_,c,b'⟩,⟨ik,_,_,ck,p'⟩,⟨ik,_,_,ck,q'⟩,r,s⟩

namespace SourceAtlas
variable (ctx : SourceAtlas Z D N U H V θ)
include ctx

theoremₛ insert (p : Piece D U V H θ) (ja : Le_d j p.x) (jy : Level_d p.code j y)
    (s : M.SuccessorOf j k) (lim : M.IsLimitOrdinal y) :
    ∃ q : Piece D U V H θ, ∃ f z r t, Le_d z q.x ∧ Level_d f j z ∧ Level_d q.code z y ∧
      Through D j z y p.code f q.code ∧ Suffix_d D f j r z t := by
  have op := ctx.ord_src p
  have kp := ja.below op s.predecessor_mem
  obtain ⟨u,_,ku,_⟩ := p.emb.fn.level (.inr kp)
  have uy := p.emb.2.1.2.1 _ _ _ _ s.predecessor_mem ja ku jy
  obtain ⟨v,vy,uv⟩ := lim.2.2 _ uy
  have yt := (p.emb.le ja jy).inside ctx.target p.piece.1
  obtain ⟨w,hit⟩ := ctx.level (ctx.target.transitive _ yt _ vy)
  obtain ⟨q,_,j',f,h,fit⟩ := ctx.joint p w
  obtain ⟨r,rq,rv⟩ := j'.level hit
  obtain ⟨z,zq,jz,zy,m⟩ := ctx.transport p q h fit ja jy
  have oq := ctx.ord_src q
  have ob := ctx.target.mem q.piece.1
  have rz := q.emb.reflect_lt Z oq ob rq zq rv zy vy
  have gap : Skips_d f j r z := by
    refine ⟨jz,rz,?_⟩
    intro i ij a ia
    have ik := pred_cases Z s ij
    obtain ⟨b,bz,kb,bu⟩ := m.eq.level m.first m.last m.full (.inr s.predecessor_mem) ku
    have br := q.emb.reflect_lt Z oq ob (bz.trans zq oq) rq bu rv uv
    exact (m.first.below (.inr s.predecessor_mem) ik ia kb).inside (oq.mem (zq.below oq rz)) br
  obtain ⟨_,_,ci,x⟩ := p.piece.2.1
  obtain ⟨t,b'⟩ := ctx.upper.common_suffix q.mem ci h
    (.inr (ja.inside (ctx.data.1.ord p.mem ci) x)) gap
  exact ⟨q,f,z,r,t,zq,jz,zy,m,b'⟩

theoremₛ directed (yt : M.mem y θ) (lim : M.IsLimitOrdinal y)
    (l : Leg_d D u y f) (n : Leg_d D u y g) : LowerJoin_d D u y f g := by
  obtain ⟨p,i,j,e,d,ja,iu,jy,w,v,a',b'⟩ := ctx.two yt l n
  rcases limit_or_next Z (ja.ord (ctx.ord_src p)) w.1 with h|⟨k,s⟩
  · exact (lower_join ctx.old (ctx.earlier p ja) h w v).map p.emb (ctx.ord_src p)
      ja iu jy w v a' b'
  obtain ⟨q,m,z,r,t,zq,jz,zy,h,b⟩ := ctx.insert p ja jy s lim
  obtain ⟨x,xz,ix,xu⟩ := h.eq.level h.first h.last h.full (.inr w.1) iu
  obtain ⟨_,r',m',n'⟩ := h.eq.image h.first h.last h.full (.inl rfl) xz (.inl rfl)
    ix jz w a' h.ord
  obtain ⟨_,r'',m'',n''⟩ := h.eq.image h.first h.last h.full (.inl rfl) xz (.inl rfl)
    ix jz v b' h.ord
  exact (b.join w v ix m' m'').map q.emb (ctx.ord_src q) zq xu zy r' r'' n' n''

end SourceAtlas

end InfinitaryCombinatorics.Jensen.MorassTwo
