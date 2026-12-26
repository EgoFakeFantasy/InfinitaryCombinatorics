import MorassTwoProjectMap
import MorassTwoSpans
import MorassTwoTraces

/-! # Rigidity of an upper map on old coordinates

If an inclusion is available then an upper map hitting a strict
source level agrees with it through that level. For a new limit row
we will recover the same conclusion by surjectivity of the actions
on the old rows. The induction used for rigidity is internal.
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


set_predicate FixesThrough_d / morassTwoFixesThrough_m (D y f) in M :=
  ⟪(∀ x, Le_d(x,y) → Level_d(f,x,x)) ∧
    (∀ x u, Le_d(x,y) → Label_d(D,x,u) → Point_d(f,x,u,u)) ∧
    ∀ i j e, Le_d(j,y) → Leg_d(D,i,j,e) → Image_d(f,i,j,e,e)⟫

theoremₛ FixesThrough_d.below (h : FixesThrough_d D y f) : FixedBelow_d D y f :=
  ⟨fun _ l => h.1 _ (.inr l),fun _ l _ => h.2.1 _ _ (.inr l),
    fun _ l _ _ => h.2.2 _ _ _ (.inr l)⟩

theoremₛ Lefts_d.old (h : Lefts_d D U i j a b) (st : Stage Z D N) (bn : M.mem b N)
    (s : Stages_d D U H) (oh : M.IsOrdinal H) (jh : M.mem j H)
    (ci : Cell_d U i a A) (cj : Cell_d U j b B) (l : Leg_d U i j f)
    (xa : M.mem x a) (ya : M.mem y a) (xy : Level_d f x y) :
    x = y ∧ FixesThrough_d D y f := by
  obtain ⟨_,m,q⟩ := h.inclusion st bn (s.row jh cj) ci
  obtain ⟨rfl,t⟩ := s.agreement Z oh jh _ l.1 _ _ _ _ _ _ _
    ci m l ya xa (q.2.1 _ ya) xy
  have oa := st.ord.mem (st.down bn h.1)
  have low {z} (p : Le_d z y) : Le_d z a := .inr (p.inside oa xa)
  exact ⟨rfl,fun _ p => t.1 _ _ p (q.2.1 _ (p.inside oa xa)),
    fun _ _ p lab => t.2.1 _ _ _ p lab (q.2.2.1 _ _ (low p) lab),
    fun _ _ _ p e => t.2.2 _ _ _ _ p e (q.2.2.2 _ _ _ (low p) e)⟩

theoremₛ Embedding_d.not_lower (em : Embedding_d D a b f) (Z : M.Models ZF)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (xa : M.mem x a) (xy : Level_d f x y) :
    Le_d x y := by
  obtain ⟨_,e⟩ := em.level_map Z oa ob
  exact not_below_source Z e.arrow oa ob (e.entry em xa xy)

/-- A surjective point action at a fixed level is the identity. -/
theoremₛ Embedding_d.rigid_point (em : Embedding_d D a b f) (st : Stage Z D N)
    (xn : M.mem x N) (xa : Le_d x a) (xx : Level_d f x x)
    (onto : ∀ v, Label_d D x v → ∃ u, Label_d D x u ∧ Point_d f x u v)
    (lab : Label_d D x u) : Point_d f x u u := by
  obtain ⟨w,A,c⟩ := st.cell xn
  have ow := (st.row xn c).1
  obtainₛ X, read := ⟪p ∈ w | ∃ q, (p ∈ w ∧ Point_d(f,x,p,q)) ∧ ¬ Same_d(p,q)⟫
  have strict {p q r s} (pw : M.mem p w) (rw : M.mem r w)
      (pq : Point_d f x p q) (rs : Point_d f x r s) (pr : M.mem p r) : M.mem q s :=
    em.2.1.2.2.1 _ _ _ _ _ xa ⟨_,_,c,pw⟩ ⟨_,_,c,rw⟩ pr pq rs
  obtain ⟨v,_,uv,_⟩ := em.fn.point xa xx lab
  suffices u = v from this.symm ▸ uv
  refine same_position Z ow (fun p q => M.mem p w ∧ Point_d f x p q) read
    ?_ ?_ (st.point xn c lab) ⟨st.point xn c lab,uv⟩
  · rintro p q r ⟨pw,pq⟩ rp
    have rw := ow.transitive _ pw _ rp
    obtain ⟨s,_,rs,_⟩ := em.fn.point xa xx (show Label_d D x r from ⟨_,_,c,rw⟩)
    exact ⟨s,strict rw pw rs pq rp,rw,rs⟩
  rintro p q s ⟨pw,pq⟩ sq
  have lp : Label_d D x p := ⟨_,_,c,pw⟩
  obtain ⟨_,lq,pq',_⟩ := em.fn.point xa xx lp
  obtain rfl := em.point_eq xa lp pq pq'
  have ls : Label_d D x s := ⟨_,_,c,ow.transitive _ (st.point xn c lq) _ sq⟩
  obtain ⟨r,lr,rs⟩ := onto _ ls
  have rw := st.point xn c lr
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  rcases ow.compare_eq_l Z.1 rw pw with rfl|rp|pr
  · exact (ir _ ((em.point_eq xa lp rs pq) ▸ sq)).elim
  · exact ⟨r,rp,rw,rs⟩
  exact (ir _ ((ow.mem (st.point xn c lq)).transitive _ sq _ (strict pw rw pq rs pr))).elim

theoremₛ Embedding_d.rigid_image (em : Embedding_d D a b f)
    (st : Stage Z D N) (jn : M.mem j N) (ja : Le_d j a)
    (ii : Level_d f i i) (jj : Level_d f j j) (e' : Leg_d D i j e)
    (fi : ∀ x, Label_d D i x → Point_d f i x x)
    (fj : ∀ y, Label_d D j y → Point_d f j y y) : Image_d f i j e e := by
  obtain ⟨t,l,q,_⟩ := em.fn.image ja ii jj e'
  obtain ⟨_,_,ci⟩ := st.cell (st.down jn e'.1)
  obtain ⟨_,_,cj⟩ := st.cell jn
  suffices e = t from this.symm ▸ q
  refine graph_eq Z (st.arrow jn ci cj e').fn (st.arrow jn ci cj l).fn ?_
  intro x y z xy xz
  obtain ⟨lx,ly⟩ := st.bounds jn e' xy
  exact st.value jn l (em.2.2.2 _ _ _ _ _ _ _ _ ja e' xy q (fi _ lx) (fj _ ly)) xz

end InfinitaryCombinatorics.Jensen.MorassTwo
