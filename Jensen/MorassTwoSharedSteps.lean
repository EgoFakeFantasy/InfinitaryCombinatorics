import MorassTwoSharedTop
import MorassTwoMarkCriterion

/-! # Three relations on the proper levels

Use horizontal edges, two-point rectangles of the projection, and
the point actions of upper maps. The latter only have to agree on
coordinates strictly below κ. Nothing in the comparison identifies
maps as codes or asks that the diagrams have canonical registries.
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

namespace AtTop
variable (ctx : AtTop Z κ θ D U V L)
include ctx

theoremₛ early_label (ik : M.mem i κ) (l : Pt_d D i x) : M.mem x κ := by
  obtain ⟨_,_,c,h⟩ := l
  exact ctx.ord.transitive _ (ctx.lowRows _ ik _ _ c) _ h

theoremₛ early_level (ik : M.mem i κ) (l : Pt_d V i x) : M.mem x κ := by
  obtain ⟨_,_,c,h⟩ := l
  obtain ⟨_,d⟩ := ctx.cell ik c
  exact ctx.ord.transitive _ (ctx.bound _ ik _ _ d) _ h

theoremₛ next_edge (ik : M.mem i κ) (l : Pt_d D i x) :
    ∃ j y, M.mem j κ ∧ Edge_d D i x j y := by
  obtain ⟨j,jk,ij⟩ := ctx.lim.2.2 _ ik
  obtain ⟨_,_,cj⟩ := ctx.low.cell jk
  obtain ⟨_,m⟩ := (ctx.low.row jk cj).2.1
  obtain ⟨_,_,g,_⟩ := ctx.low.reaches jk _ ij _ ⟨_,_,cj,m⟩
  obtain ⟨y,t⟩ := ctx.low.get jk g l
  exact ⟨j,y,jk,_,g,t⟩

end AtTop

structure SharedSteps (Z : M.Models ZF) (κ θ D U V L D' U' V' L' : M.Domain) : Prop where
  src : AtTop Z κ θ D U V L
  dst : AtTop Z κ θ D' U' V' L'
  projected : SameRects_d V V' κ
  edges : ∀ {j i a b}, M.mem j κ → (Edge_d D i a j b ↔ Edge_d D' i a j b)
  points : ∀ {i a u j b v}, M.mem i κ → M.mem a κ → M.mem u κ →
    M.mem j κ → M.mem b κ → M.mem v κ →
    (LaterMark_d U i a u j b v ↔ LaterMark_d U' i a u j b v)

namespace SharedSteps
variable (same : SharedSteps Z κ θ D U V L D' U' V' L')
include same

theoremₛ symm : SharedSteps Z κ θ D' U' V' L' D U V L :=
  ⟨same.dst,same.src,same.projected.symm,fun jk => (same.edges jk).symm,
    fun ik ak uk jk bk vk => (same.points ik ak uk jk bk vk).symm⟩

theoremₛ top : SharedTop Z V V' κ L L' θ :=
  ⟨same.src.top,same.src.hl,same.src.last,same.dst.top,same.dst.hl,same.dst.last,same.projected⟩

theoremₛ point (ik : M.mem i κ) (l : Pt_d D i x) : Pt_d D' i x := by
  obtain ⟨_,_,jk,e⟩ := same.src.next_edge ik l
  exact (same.dst.low.pts jk ((same.edges jk).mp e)).1

theoremₛ rise (path : Path_d V κ p) (r : Rise_d D U p i u j v) :
    Rise_d D' U' p i u j v := by
  have ctx : Along Z D κ U V κ p := ⟨same.src.toProjection,same.src.lim,path⟩
  obtain ⟨a,b,m,ia,jb,l,ab,lab,uv⟩ := r
  have ak := ctx.inside ia
  have bk := ctx.inside jb
  have uk := same.src.early_label ak lab
  have vk := same.src.early_label bk ((ctx.emb ia jb l ab).label (.inl rfl) ab lab uv)
  obtain ⟨n,h,g,t⟩ := (same.points (path.idx ia) ak uk (path.idx jb) bk vk).mp ⟨m,l,ab,uv⟩
  exact ⟨a,b,n,ia,jb,h,g,same.point ak lab,t⟩

theoremₛ meet (path : Path_d V κ p) (m : Coalesces_d D U p i u j v) :
    Coalesces_d D' U' p i u j v := by
  obtain ⟨k,w,a,b⟩ := m
  exact ⟨k,w,same.rise path a,same.rise path b⟩

theoremₛ column (path : Path_d V κ p) (c : Column_d D U p r) : Column_d D' U' p r := by
  have path' := same.projected.paths (proper_stage same.dst.top same.dst.hl) same.src.lim path
  exact ⟨c.1,c.2.1,fun _ _ e _ _ => (c.read e).trans ⟨same.meet path,same.symm.meet path'⟩⟩

theoremₛ rank (path : Path_d V κ p) (rank : ColumnRank_d D U p T w) :
    ColumnRank_d D' U' p T w := by
  have path' := same.projected.paths (proper_stage same.dst.top same.dst.hl) same.src.lim path
  exact ⟨rank.1,rank.2.1,fun _ _ e => ⟨same.column path (rank.col e),rank.mem e⟩,
    fun _ c => rank.get (same.symm.column path' c),rank.2.2.2.2⟩

theoremₛ rows (base : Base Z ω κ) (r : ColumnRows_d D U V κ θ R) :
    ColumnRows_d D' U' V' κ θ R := by
  refine ⟨r.1,?_⟩
  intro x xt w T cell
  obtain ⟨p,a,b⟩ := r.2 _ xt _ _ cell
  exact ⟨p,same.top.at_point base xt a,same.rank a.1 b⟩

end SharedSteps

end InfinitaryCombinatorics.Jensen.MorassTwo
