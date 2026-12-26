import MorassTwoPlot

/-! # Vertical composition as an internal set

The existential graphs retain the actual intermediate values. This
constructs a code in one common bound for all pairs of embeddings,
regardless of extra entries outside their source segments.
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


theoremₛ Embedding_d.label (h : Embedding_d D a b f) (l : Le_d i a)
    (t : Level_d f i j) (lab : Label_d D i x) (p : Point_d f i x y) : Label_d D j y := by
  obtain ⟨_,m,_,eq⟩ := h.fn.point l t lab
  exact (eq _ p).symm ▸ m

theoremₛ Embedding_d.leg (h : Embedding_d D a b f) (l : Le_d j a)
    (s : Level_d f i u) (t : Level_d f j v) (leg : Leg_d D i j e)
    (p : Image_d f i j e r) : Leg_d D u v r := by
  obtain ⟨_,m,_,eq⟩ := h.fn.image l s t leg
  exact (eq _ p).symm ▸ m

theoremₛ Critical_d.label (cr : Critical_d D i x) : Label_d D i x := by
  obtain ⟨_,_,_,_,_,_,cell,lab,_⟩ := cr
  exact ⟨_,_,cell,lab⟩

set_predicate ThroughLevel_d / morassTwoThroughLevel_m (f g i j) in M :=
  ⟪∃ u, Level_d(f,i,u) ∧ Level_d(g,u,j)⟫

set_predicate ThroughPoint_d / morassTwoThroughPoint_m (f g i x y) in M :=
  ⟪∃ u z, Level_d(f,i,u) ∧ Point_d(f,i,x,z) ∧ Point_d(g,u,z,y)⟫

set_predicate ThroughImage_d / morassTwoThroughImage_m (f g i j e t) in M :=
  ⟪∃ u v r, Level_d(f,i,u) ∧ Level_d(f,j,v) ∧ Image_d(f,i,j,e,r) ∧ Image_d(g,u,v,r,t)⟫

theoremₛ Space.product_picture (bound : Space D H W K) (Z : M.Models ZF)
    (ord : M.IsOrdinal H) (f g : M.Domain) :
    ∃ m, M.mem m K ∧ Picture D H W m (ThroughLevel_d f g)
      (ThroughPoint_d f g) (ThroughImage_d f g) := by
  let I := pairs Z
  obtainₛ L, gl, l := ⟪i, j ∈ W | ThroughLevel_d(f,g,i,j)⟫ using I
  obtainₛ P, gp, p := ⟪z, y ∈ W | ∃ i x, kpair_sat_l(z,i,x) ∧ ThroughPoint_d(f,g,i,x,y)⟫ using I
  obtainₛ T, gt, t := ⟪z, r ∈ W | ∃ i j e, Rd_triple_d(z,i,j,e) ∧
    ThroughImage_d(f,g,i,j,e,r)⟫ using I
  exact bound.plot Z ord _ _ _ ⟨L,gl.1,l⟩ ⟨P,gp.1,p⟩ ⟨T,gt.1,t⟩

/-- Read a specified intermediate level, eliminating the existential
witness only after using uniqueness on the source. -/
theoremₛ ThroughPoint_d.read (r : ThroughPoint_d f g i x z)
    (s : Embedding_d D a b f) (l : Le_d i a) (e : Level_d f i j) (lab : Label_d D i x) :
    ∃ y, Label_d D j y ∧ Point_d f i x y ∧ Point_d g j y z := by
  obtain ⟨_,y,t,xy,yz⟩ := r
  obtain rfl := s.level_eq l e t
  exact ⟨y,s.label l e lab xy,xy,yz⟩

theoremₛ ThroughImage_d.read (r : ThroughImage_d f g i j e t)
    (s : Embedding_d D a b f) (o : M.IsOrdinal a) (l : Le_d j a)
    (h : Level_d f i u) (k : Level_d f j v) (leg : Leg_d D i j e) :
    ∃ y, Leg_d D u v y ∧ Image_d f i j e y ∧ Image_d g u v y t := by
  obtain ⟨_,_,y,h',k',ey,yt⟩ := r
  obtain rfl := s.level_eq (.inr (l.below o leg.1)) h h'
  obtain rfl := s.level_eq l k k'
  exact ⟨y,s.leg l h k leg ey,ey,yt⟩

theoremₛ Space.multiply (bound : Space D H W K) (ctx : Stage Z D H) (ah : M.mem a H)
    (ch : M.mem c H) (s : Embedding_d D a b f) (t : Embedding_d D b c g) :
    ∃ m, M.mem m K ∧ Embedding_d D a c m ∧ Vertical_d D a f g m := by
  obtain ⟨m,mk,read⟩ := bound.product_picture Z ctx.ord f g
  have o := ctx.ord.mem ah
  have lev {i} (l : Le_d i a) (j) := read.level i j (l.inside ctx.ord ah)
  have pt {i x} (l : Le_d i a) (e : Label_d D i x) (y) :=
    read.point i x y (l.inside ctx.ord ah) e
  have im {i j e} (l : Le_d j a) (r : Leg_d D i j e) (y) :=
    read.image i j e y (l.inside ctx.ord ah) r
  have prod : Vertical_d D a f g m := by
    refine ⟨?_,?_,?_⟩
    · intro i u v l iu uv
      exact (lev l v).mpr ⟨bound.level _ ((t.le (s.le l iu) uv).inside ctx.ord ch),u,iu,uv⟩
    · intro i j x y z l e ij xy yz
      obtain ⟨_,_,jk,_⟩ := t.fn.level (s.le l ij)
      exact (pt l e z).mpr ⟨bound.label _ _ (t.label (s.le l ij) jk (s.label l ij e xy) yz),
        j,y,ij,xy,yz⟩
    intro i j u v e r y l z iu jv er ry
    have vb := s.le l jv
    obtain ⟨_,_,uk,_⟩ := t.fn.level (s.le (.inr (l.below o z.1)) iu)
    obtain ⟨_,_,vn,_⟩ := t.fn.level vb
    exact (im l z y).mpr ⟨bound.arrow _ _ _ (t.leg vb uk vn (s.leg l iu jv z er) ry),
      u,v,r,iu,jv,er,ry⟩
  refine ⟨m,mk,⟨⟨?_,?_,?_⟩,⟨prod.1 _ _ _ (.inl rfl) s.2.1.1 t.2.1.1,?_,?_,?_⟩,?_,?_⟩,prod⟩
  · intro i l
    obtain ⟨j,jb,ij,eq⟩ := s.fn.level l
    obtain ⟨k,kc,jk,eq'⟩ := t.fn.level jb
    refine ⟨k,kc,prod.1 _ _ _ l ij jk,?_⟩
    intro w iw
    obtain ⟨_,_,iu,uw⟩ := (lev l w).mp iw
    obtain rfl := eq _ iu
    exact eq' _ uw
  · intro i k x l ik e
    obtain ⟨_,j,ij,jk⟩ := (lev l k).mp ik
    obtain ⟨y,lab,xy,eq⟩ := s.fn.point l ij e
    obtain ⟨z,lab',yz,eq'⟩ := t.fn.point (s.le l ij) jk lab
    refine ⟨z,lab',prod.2.1 _ _ _ _ _ l e ij xy yz,?_⟩
    intro w xw
    obtain ⟨_,_,xu,uw⟩ := ((pt l e w).mp xw).2.read s l ij e
    obtain rfl := eq _ xu
    exact eq' _ uw
  · intro i j u v e l iu jv r
    have ia : Le_d i a := .inr (l.below o r.1)
    obtain ⟨_,p,ip,pu⟩ := (lev ia u).mp iu
    obtain ⟨_,q,jq,qv⟩ := (lev l v).mp jv
    obtain ⟨x,leg,ex,eq⟩ := s.fn.image l ip jq r
    obtain ⟨y,leg',xy,eq'⟩ := t.fn.image (s.le l jq) pu qv leg
    refine ⟨y,leg',prod.2.2 _ _ _ _ _ _ _ l r ip jq ex xy,?_⟩
    intro w ew
    obtain ⟨_,_,ez,zw⟩ := ((im l r w).mp ew).2.read s o l ip jq r
    obtain rfl := eq _ ez
    exact eq' _ zw
  · intro i j u v ij l iu jv
    obtain ⟨_,_,ip,pu⟩ := (lev (.inr (l.below o ij)) u).mp iu
    obtain ⟨_,_,jq,qv⟩ := (lev l v).mp jv
    exact t.2.1.2.1 _ _ _ _ (s.2.1.2.1 _ _ _ _ ij l ip jq) (s.le l jq) pu qv
  · intro i x y u v l e d xy xu yv
    obtain ⟨_,jb,ij,_⟩ := s.fn.level l
    obtain ⟨_,p,xa,au⟩ := ((pt l e u).mp xu).2.read s l ij e
    obtain ⟨_,q,yb,bv⟩ := ((pt l d v).mp yv).2.read s l ij d
    exact t.2.1.2.2.1 _ _ _ _ _ jb p q (s.2.1.2.2.1 _ _ _ _ _ l e d xy xa yb) au bv
  · intro i k x z ia e ik xz
    obtain ⟨_,_,ij,jk⟩ := (lev (.inr ia) k).mp ik
    obtain ⟨_,_,xy,yz⟩ := ((pt (.inr ia) e.label z).mp xz).2.read s (.inr ia) ij e.label
    exact t.2.1.2.2.2 _ _ _ _ (s.lt ia ij) (s.2.1.2.2.2 _ _ _ _ ia e ij xy) jk yz
  · intro i j k p q r u v w l ip jq kr h pu qv rw
    have ja : Le_d j a := .inr (l.below o jq.1)
    obtain ⟨_,_,ix,_⟩ := s.fn.level (.inr (l.below o kr.1))
    obtain ⟨_,_,jy,_⟩ := s.fn.level ja
    obtain ⟨_,zb,kz,_⟩ := s.fn.level l
    obtain ⟨_,e,pa,au⟩ := ((im ja ip u).mp pu).2.read s o ja ix jy ip
    obtain ⟨_,d,qb,bv⟩ := ((im l jq v).mp qv).2.read s o l jy kz jq
    obtain ⟨_,n,rc,cw⟩ := ((im l kr w).mp rw).2.read s o l ix kz kr
    exact t.2.2.1 _ _ _ _ _ _ _ _ _ zb e d n
      (s.2.2.1 _ _ _ _ _ _ _ _ _ l ip jq kr h pa qb rc) au bv cw
  intro i j e x y w u v l r xy ew xu yv
  have ia : Le_d i a := .inr (l.below o r.1)
  obtain ⟨l₁,l₂⟩ := ctx.bounds (l.inside ctx.ord ah) (show Map_d D i j e from r) xy
  obtain ⟨_,_,ip,_⟩ := s.fn.level ia
  obtain ⟨_,qb,jq,_⟩ := s.fn.level l
  obtain ⟨_,leg,er,rw⟩ := ((im l r w).mp ew).2.read s o l ip jq r
  obtain ⟨_,_,xa,au⟩ := ((pt ia l₁ u).mp xu).2.read s ia ip l₁
  obtain ⟨_,_,yb,bv⟩ := ((pt l l₂ v).mp yv).2.read s l jq l₂
  exact t.2.2.2 _ _ _ _ _ _ _ _ qb leg (s.2.2.2 _ _ _ _ _ _ _ _ l r xy er xa yb) rw au bv

end InfinitaryCombinatorics.Jensen.MorassTwo
