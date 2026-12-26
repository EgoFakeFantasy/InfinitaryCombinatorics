import MorassTwoColumnMaps
import MorassTwoUpperFactors

/-! # Recovery of a previously constructed point row

If the projected path is constant from i on, every class already
has its representative at i. Evaluation at i gives the actual
ordinal collapse. No hypothesis on the cofinality is used.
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


set_predicate ConstantTail_d / morassTwoConstantTail_m (H p i x) in M :=
  ⟪rd_entry0_sat_l(i,x,p) ∧ ∀ j ∈ H, i ∈ j → rd_entry0_sat_l(j,x,p)⟫

namespace Along
variable (ctx : Along Z D N U V H p)
include ctx

theoremₛ fixed (ix : Rd_entry_d i x p) (jx : Rd_entry_d j x p)
    (ij : M.mem i j) (lab : Label_d D x u) : Rise_d D U p i u j u := by
  obtain ⟨_,l,t⟩ := ctx.lift ix jx ij
  obtain ⟨_,_,c,m⟩ := ctx.coordinate ix
  have s : UpperDiagram Z D N U H := ⟨ctx.low,ctx.ord,ctx.up,ctx.bound⟩
  have h := (s.old (ctx.path.idx jx) c l m m t).2
  exact ⟨x,x,_,ix,jx,l,t,lab,h.2.1 _ _ (.inl rfl) lab⟩

theoremₛ at_constant (tail : ConstantTail_d H p i x) (c : Column_d D U p r) :
    ∃ u, Rd_entry_d i u r := by
  obtain ⟨_,_,m⟩ := c.2.1
  obtain ⟨j,jh,ij,kj⟩ :=
    higher Z ctx.lim (ctx.path.idx tail.1) (ctx.site_idx (c.site m))
  obtain ⟨u,n⟩ := ctx.later c m kj jh
  obtain ⟨_,t,l⟩ := c.site n
  have jx := tail.2 _ jh ij
  obtain rfl := ctx.path.eq t jx
  exact ⟨u,(c.read n).mpr (ctx.after (ctx.fixed tail.1 jx ij l)).symm⟩

theoremₛ constant_rank (tail : ConstantTail_d H p i x) (cell : Cell_d D x w A) :
    ∃ T, ColumnRank_d D U p T w ∧
      ∀ u, Label_d D x u → AtColumn_d T i u u := by
  let I := pairs Z
  have xn := ctx.inside tail.1
  obtain ⟨X,cols⟩ := ctx.column_set
  obtainₛ (point) T, fn, read := ⟪r ∈ X ↦ u ∈ w | rd_entry0_sat_l(i,u,r)⟫ using I
  case value =>
    intro r rx
    have c := (cols _).mp rx
    obtain ⟨u,t⟩ := ctx.at_constant tail c
    obtain ⟨_,a₀,l⟩ := c.site t
    obtain rfl := ctx.path.eq a₀ tail.1
    exact ⟨u,ctx.low.point xn cell l,t,fun _ => ctx.value c t⟩
  have idrow u (l : Label_d D x u) : AtColumn_d T i u u := by
    obtain ⟨r,c,t⟩ := ctx.column (i := i) (u := u) ⟨x,tail.1,l⟩
    exact ⟨r,t,(read _ _).mpr ⟨(cols _).mpr c,t⟩⟩
  refine ⟨T,⟨(ctx.low.row xn cell).1,fn.1.1,?_,?_,?_,?_⟩,idrow⟩
  · exact fun _ _ e => ⟨(cols _).mp (fn.input_mem_of_pairMember e),fn.output_mem_of_pairMember e⟩
  · intro r c
    obtain ⟨_,_,t⟩ := fn.2.2 _ ((cols _).mpr c)
    exact ⟨_,t⟩
  · intro u uw
    obtain ⟨_,_,t⟩ := idrow u ⟨_,_,cell,uw⟩
    exact ⟨_,t⟩
  intro r s u v a₀ b₀
  obtain ⟨m,h⟩ := (read _ _).mp a₀
  obtain ⟨n,k⟩ := (read _ _).mp b₀
  exact ctx.test ((cols _).mp m) ((cols _).mp n) h k

theoremₛ constant_values (tail : ConstantTail_d H p i x) (cell : Cell_d D x w A)
    (rank : ColumnRank_d D U p T v) :
    v = w ∧ ∀ u, Label_d D x u → AtColumn_d T i u u := by
  obtain ⟨_,r,h⟩ := ctx.constant_rank tail cell
  obtain ⟨e,f⟩ := rank.unique Z r
  exact ⟨f,e.symm ▸ h⟩

end Along

end InfinitaryCombinatorics.Jensen.MorassTwo
