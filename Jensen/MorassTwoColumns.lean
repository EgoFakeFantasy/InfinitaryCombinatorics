import MorassTwoCoalesces

/-! # The point classes are sets in the model

A column records exactly the earlier and later representatives
of one limit point. The set of columns is obtained by separation
from a power set. No external choice of representatives is used.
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


set_predicate Column_d / morassTwoColumn_m (D U p r) in M :=
  ⟪(∀ t ∈ r, ∃ i u, kpair_sat_l(t,i,u)) ∧
    (∃ i u, rd_entry0_sat_l(i,u,r)) ∧
    ∀ i u, rd_entry0_sat_l(i,u,r) →
      ∀ j v, rd_entry0_sat_l(j,v,r) ↔ Coalesces_d(D,U,p,i,u,j,v)⟫

namespace Column_d
variable (col : Column_d D U p r)
include col

theoremₛ read (c : Rd_entry_d i u r) :
    Rd_entry_d j v r ↔ Coalesces_d D U p i u j v := col.2.2 _ _ c _ _

theoremₛ site (c : Rd_entry_d i u r) : FibrePoint_d D p i u := ((col.read c).mp c).src

theoremₛ ext (Z : M.Models ZF) (other : Column_d D U p s)
    (a₀ : Rd_entry_d i u r) (b₀ : Rd_entry_d i u s) : r = s := by
  have eq j v : Rd_entry_d j v r ↔ Rd_entry_d j v s :=
    (col.read a₀).trans (other.read b₀).symm
  exact Z.1.eq_of_same_members _ _ fun t =>
    ⟨relation_subset Z col.1 (fun _ _ => (eq _ _).mp) t,
      relation_subset Z other.1 (fun _ _ => (eq _ _).mpr) t⟩

end Column_d

namespace Along
variable (ctx : Along Z D N U V H p)
include ctx

theoremₛ column_set : ∃ X, ∀ r, M.mem r X ↔ Column_d D U p r := by
  let I := pairs Z
  obtain ⟨W,labels⟩ := path_bound Z D
  obtainₛ A, prod := ⟪H × W⟫ using I
  obtainₛ P, ps := ⟪𝒫(A)⟫
  obtainₛ X, read := ⟪r ∈ P | Column_d(D,U,p,r)⟫
  refine ⟨X,fun r => (read _).trans ⟨And.right,fun h => ⟨(ps _).mpr ?_,h⟩⟩⟩
  intro t m
  obtain ⟨i,u,q⟩ := h.1 _ m
  have site := h.site (i := i) (u := u) ⟨t,q,m⟩
  obtain ⟨_,ix,v⟩ := site
  exact (prod _).mpr ⟨i,ctx.path.idx ix,u,labels _ _ v,q⟩

theoremₛ column (l : FibrePoint_d D p i u) :
    ∃ r, Column_d D U p r ∧ Rd_entry_d i u r := by
  let I := pairs Z
  obtain ⟨W,labels⟩ := path_bound Z D
  obtainₛ A, add := ⟪H ∪ W⟫
  obtainₛ r, rel, read := ⟪j, v ∈ A | Coalesces_d(D,U,p,i,u,j,v)⟫ using I
  have e j v : Rd_entry_d j v r ↔ Coalesces_d D U p i u j v := by
    apply (read _ _).trans
    refine ⟨fun h => h.2.2,fun h => ⟨?_,?_,h⟩⟩
    · exact (add _).mpr (.inl (ctx.site_idx h.symm.src))
    obtain ⟨_,_,lab⟩ := h.symm.src
    exact (add _).mpr (.inr (labels _ _ lab))
  have m := (e _ _).mpr (ctx.same l)
  refine ⟨r,⟨rel.1,⟨_,_,m⟩,?_⟩,m⟩
  intro j v t k w
  have a₀ := (e _ _).mp t
  exact (e _ _).trans ⟨ctx.trans a₀.symm,ctx.trans a₀⟩

theoremₛ value (col : Column_d D U p r) (a₀ : Rd_entry_d i u r)
    (b₀ : Rd_entry_d i v r) : u = v :=
  ctx.single ((col.read a₀).mp b₀)

theoremₛ later (col : Column_d D U p r) (m : Rd_entry_d i u r)
    (ij : M.mem i j) (jh : M.mem j H) : ∃ v, Rd_entry_d j v r := by
  obtain ⟨v,h⟩ := ctx.rise (col.site m) ij jh
  exact ⟨v,(col.read m).mpr (ctx.after h)⟩

theoremₛ pair (a₁ : Column_d D U p r) (a₂ : Column_d D U p s) :
    ∃ i u v, Rd_entry_d i u r ∧ Rd_entry_d i v s := by
  obtain ⟨_,_,m⟩ := a₁.2.1
  obtain ⟨_,_,n⟩ := a₂.2.1
  obtain ⟨i,ih,a,b⟩ := higher Z ctx.lim (ctx.site_idx (a₁.site m)) (ctx.site_idx (a₂.site n))
  obtain ⟨u,x⟩ := ctx.later a₁ m a ih
  obtain ⟨v,y⟩ := ctx.later a₂ n b ih
  exact ⟨i,u,v,x,y⟩

end Along

end InfinitaryCombinatorics.Jensen.MorassTwo
