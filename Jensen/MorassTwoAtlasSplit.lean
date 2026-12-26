import MorassTwoAtlasOrder
import MorassStraightInclusions

/-! # A pair of arrows witnessing a split in a target row

Adjacent target levels are represented by adjacent source levels.
Evaluate the two old maps at their critical point. The strict order
of the two resulting values identifies the inclusion in any later
representation of this pair and that point.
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


structure OrderedFork (D x y f g a b c : M.Domain) : Prop where
  first : Leg_d D x y f
  last : Leg_d D x y g
  split : Critical_d D x a
  left : Rd_entry_d a b f
  right : Rd_entry_d a c g
  lt : M.mem b c

theoremₛ OrderedFork.ne (s : OrderedFork D x y f g a b c)
    (Z : M.Models ZF) (rows : GraphRows_d D θ) (ot : M.IsOrdinal θ) (yt : M.mem y θ) :
    f ≠ g := by
  intro h
  subst g
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (rows.value ot yt s.first s.left s.right ▸ s.lt)

theoremₛ smaller_fixed (st : Stage Z D N) (jn : M.mem j N) (next : M.SuccessorOf j i)
    (ci : Cell_d D i w A) (l : Leg_d D i j e) (r : Leg_d D i j d)
    (ab : Rd_entry_d a b e) (ac : Rd_entry_d a c d) (bc : M.mem b c) : Fixed_d w e := by
  obtain ⟨_,_,cj⟩ := st.cell jn
  obtain ⟨_,_,_,fix,_,_,cases⟩ := (st.row jn cj).fork next ci
  rcases cases _ (st.entry jn cj l) with rfl|rfl
  · exact fix
  rcases cases _ (st.entry jn cj r) with rfl|rfl
  · have m := st.arrow jn ci cj l
    have ou := (st.row (st.down jn l.1) ci).1
    have aw := (m.fn.bound_l ab).1
    have le := not_below_source Z m ou (st.row jn cj).1 ab
    obtain rfl := st.value jn r (fix _ aw) ac
    exact (le.not_lt Z ((st.row jn cj).1.mem (m.fn.bound_l ab).2) bc).elim
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (st.value jn l ab ac ▸ bc)).elim

namespace SourceAtlas
variable (ctx : SourceAtlas Z D N U H V θ)
include ctx

theoremₛ adjacent (p : Piece D U V H θ) (ia : Le_d i p.x) (ja : Le_d j p.x)
    (ix : Level_d p.code i x) (jy : Level_d p.code j y) (s : M.SuccessorOf y x) :
    M.SuccessorOf j i := by
  have ij := ctx.before p ia ja ix jy s.predecessor_mem
  have oj := ja.ord (ctx.ord_src p)
  intro t
  constructor
  · intro tj
    rcases oj.compare_eq_l Z.1 tj ij with rfl|ti|it
    · exact .inr fun _ => Iff.rfl
    · exact .inl ti
    have ta : Le_d t p.x := .inr (ja.below (ctx.ord_src p) tj)
    obtain ⟨z,_,tz,_⟩ := p.emb.fn.level ta
    have xz := p.emb.2.1.2.1 _ _ _ _ it ta ix tz
    have zy := p.emb.2.1.2.1 _ _ _ _ tj ja tz jy
    have ox := ((p.emb.le ia ix).ord (ctx.target.mem p.piece.1))
    exact ((show Le_d z x from pred_cases Z s zy).not_lt Z ox xz).elim
  rintro (ti|eq)
  · exact oj.transitive _ ij _ ti
  exact (Z.1.eq_of_same_members _ _ eq).symm ▸ ij

theoremₛ ordered (yt : M.mem y θ) (s : M.SuccessorOf y x) :
    ∃ f g a b c, OrderedFork D x y f g a b c := by
  obtain ⟨p₀,m⟩ := ctx.level (ctx.target.transitive _ yt _ s.predecessor_mem)
  obtain ⟨p₁,n⟩ := ctx.level yt
  obtain ⟨p,h,k,_⟩ := ctx.joint p₀ p₁
  obtain ⟨i,ia,ix⟩ := h.level m
  obtain ⟨j,ja,jy⟩ := k.level n
  have r := ctx.adjacent p ia ja ix jy s
  have ij := r.predecessor_mem
  have inn := ctx.earlier p ia
  have jn := ctx.earlier p ja
  obtain ⟨w,A,ci⟩ := ctx.old.cell inn
  obtain ⟨z,B,cj⟩ := ctx.old.cell jn
  have oj := (ctx.old.row jn cj).1
  obtain ⟨e,d,l,fix,g,⟨u,uw,b',v,uv,out⟩,_⟩ := (ctx.old.row jn cj).fork r ci
  have e' : Leg_d D i j e := ⟨ij,z,B,cj,l⟩
  have d' : Leg_d D i j d := ⟨ij,z,B,cj,g⟩
  have lab : Label_d D i u := ⟨w,A,ci,uw⟩
  have cr : Critical_d D i u := ⟨j,w,A,d,v,r,ci,uw,d',b',uv,out⟩
  have u' := (ctx.old.bounds jn e' (fix _ uw)).2
  have v' := (ctx.old.bounds jn d' uv).2
  have lt : M.mem u v := by
    rcases oj.compare_eq_l Z.1 (ctx.old.point jn cj u') (ctx.old.point jn cj v') with rfl|t|t
    · exact (out uw).elim
    · exact t
    exact (out ((ctx.old.row inn ci).1.transitive _ uw _ t)).elim
  obtain ⟨a,_,ua,_⟩ := p.emb.fn.point ia ix lab
  obtain ⟨b,_,ub,_⟩ := p.emb.fn.point ja jy u'
  obtain ⟨c,_,vc,_⟩ := p.emb.fn.point ja jy v'
  obtain ⟨f,lf,ef,_⟩ := p.emb.fn.image ja ix jy e'
  obtain ⟨g,lg,dg,_⟩ := p.emb.fn.image ja ix jy d'
  exact ⟨f,g,a,b,c,lf,lg,p.emb.2.1.2.2.2 _ _ _ _ (ja.below (ctx.ord_src p) ij) cr ix ua,
    p.emb.2.2.2 _ _ _ _ _ _ _ _ ja e' (fix _ uw) ef ua ub,
    p.emb.2.2.2 _ _ _ _ _ _ _ _ ja d' uv dg ua vc,
    p.emb.2.1.2.2.1 _ _ _ _ _ ja u' v' lt ub vc⟩

end SourceAtlas

end InfinitaryCombinatorics.Jensen.MorassTwo
