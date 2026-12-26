import MorassTwoProjectTriangles

/-! # Successor covering and ordinary rows of the level projection

At a successor the left branches have the same graph on the strict
levels. The right branch starts at the old endpoint and fills the
remaining interval. The only extra premise for a diagram in the
gap-one library is normalization at the first upper row.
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


set_predicate Rooted_d / morassTwoRooted_m (U H) in M :=
  ⟪∀ j ∈ H, ∀ b B, Cell_d(U,j,b,B) → Formula.satisfies_isEmpty_iff(j) →
    ∃ e, Formula.satisfies_isEmpty_iff(e) ∧ Formula.satisfies_isSuccessor_iff(b,e)⟫

namespace Projection
variable (ctx : Projection Z D N U V H)
include ctx

theoremₛ fork (jh : M.mem j H) (s : M.SuccessorOf j i) (ci : Cell_d U i a A)
    (vj : Cell_d V j b C) :
    Fork_d i a C ∧ ∀ y, M.mem y b → ∃ f x, Rd_entry_d i f C ∧ Rd_entry_d x y f := by
  have ij := s.predecessor_mem
  have row := ctx.row jh vj
  obtain ⟨all,m,d,p,r,only⟩ := row.step s ci
  have em := row.map ci p
  have ab := r.grows em
  obtain ⟨_,cj⟩ := ctx.cell jh vj
  obtain ⟨_,leg⟩ := Initial.some_map ctx.low (ctx.bound _ jh _ _ cj) ab
  obtain ⟨n,q,l⟩ := all _ leg
  obtain ⟨f,e,u⟩ := ctx.put jh ci vj q
  obtain ⟨g,t,v⟩ := ctx.put jh ci vj p
  have fix : Fixed_d a f := fun _ h => u.entry (row.map ci q) h (l.2.1.1 _ h)
  have oa := ctx.up.ord (ctx.ord.transitive _ jh _ ij) ci
  have ob := ctx.up.ord jh cj
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  constructor
  · refine ⟨f,g,e,fix,t,⟨d,r.1,?_,a,v.entry em r.1 r.2.2.1.1,ir _⟩,?_⟩
    · exact fun _ h => v.entry em (oa.transitive _ r.1 _ h) (r.2.1.1 _ h)
    intro h z
    obtain ⟨k,pk,w⟩ := (ctx.read jh ij ci vj).mp z
    rcases only _ pk with eq|⟨_,left⟩
    · refine .inr (graph_eq Z w.arrow.fn v.arrow.fn ?_)
      intro x y y' xy xy'
      have xa := (w.arrow.fn.bound_l xy).1
      exact em.level_eq (.inr xa) (eq.1 _ _ (.inr xa) (w.level xy)) (v.level xy')
    refine .inl (graph_eq Z w.arrow.fn u.arrow.fn ?_)
    intro x y y' xy xy'
    have xa := (w.arrow.fn.bound_l xy).1
    exact (w.arrow.eq xy (w.entry (row.map ci pk) xa (left.2.1.1 _ xa))).trans
      (u.arrow.eq (fix _ xa) xy')
  intro y yb
  rcases ob.compare_eq_l Z.1 ab yb with rfl|ay|ya
  · exact ⟨g,d,t,v.entry em r.1 r.2.2.1.1⟩
  · obtain ⟨x,_,xa,h⟩ := r.2.2.1.2 _ (.inr ay) (.inr yb)
    rcases xa with rfl|xa
    · exact (ir _ ((em.level_eq (.inl rfl) h em.2.1.1) ▸ yb)).elim
    exact ⟨g,x,t,v.entry em xa h⟩
  exact ⟨f,y,e,fix _ ya⟩

theoremₛ cover (jh : M.mem j H) (ij : M.mem i j) (vj : Cell_d V j b C)
    (yb : M.mem y b) : ∃ k, M.mem k j ∧ ∃ f x, Rd_entry_d k f C ∧ Rd_entry_d x y f := by
  rcases limit_or_next Z (ctx.ord.mem jh) ij with lim|⟨k,s⟩
  · obtain ⟨k,kj,_,_,m,ck,p,x,xa,h⟩ := ((ctx.row jh vj).limit lim).2.1 _ yb
    obtain ⟨f,e,u⟩ := ctx.put jh ck vj p
    exact ⟨k,kj,f,x,e,u.entry ((ctx.row jh vj).map ck p) xa h⟩
  obtain ⟨_,_,ck⟩ := ctx.up.1.cell (ctx.ord.transitive _ jh _ s.predecessor_mem)
  exact ⟨k,s.predecessor_mem,(ctx.fork jh s ck vj).2 _ yb⟩

theoremₛ diagram (root : Rooted_d U H) : Diagram_d V H := by
  refine ⟨ctx.view.1,?_⟩
  intro j jh b C vj
  obtain ⟨_,cj⟩ := ctx.cell jh vj
  obtain ⟨ord,ne,_⟩ := ctx.up.2 _ jh _ _ cj
  refine ⟨ord,ne,root _ jh _ _ cj,?_,?_,?_,?_,?_⟩
  · intro i ij a A vi f m
    obtain ⟨_,ci⟩ := ctx.cell (ctx.ord.transitive _ jh _ ij) vi
    obtain ⟨_,_,l⟩ := (ctx.read jh ij ci vj).mp m
    exact l.arrow
  · exact fun _ kj _ _ vk _ ik => ctx.triangle jh ik kj vk vj
  · intro i ij a A vi s
    obtain ⟨_,ci⟩ := ctx.cell (ctx.ord.transitive _ jh _ ij) vi
    exact (ctx.fork jh s ci vj).1
  · exact fun lim _ ij _ _ => ctx.directed jh lim ij vj
  exact fun _ ij _ => ctx.cover jh ij vj

theoremₛ stage (root : Rooted_d U H) : Stage Z V H := ⟨ctx.ord,ctx.diagram root⟩

end Projection

end InfinitaryCombinatorics.Jensen.MorassTwo
