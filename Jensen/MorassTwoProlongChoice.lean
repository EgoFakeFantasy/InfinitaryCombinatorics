import MorassTwoSpans
import MorassDirectLimit

/-! # A selected code for each prolonged upper arrow

At a direct limit, the lower diagram is already built through θ.
The old upper endpoints are cofinal in θ. A prolonged upper arrow
uses the same points and lower arrows and sends its final level to θ.
Use one internal selector for the new codes.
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


set_predicate SelectEnd_d / morassTwoSelectEnd_m (D K C a θ f g) in M :=
  ⟪∃ P, (∀ q, q ∈ P ↔ q ∈ K ∧ Embedding_d(D,a,θ,q) ∧ Prolong_d(D,a,f,q)) ∧
    g ∈ P ∧ rd_entry0_sat_l(P,g,C)⟫

theoremₛ SelectEnd_d.read (p : SelectEnd_d D K C a θ f g) :
    M.mem g K ∧ Embedding_d D a θ g ∧ Prolong_d D a f g := by
  obtain ⟨_,h,m,_⟩ := p
  exact (h g).mp m

theoremₛ SelectEnd_d.unique (p : SelectEnd_d D K C a θ f g)
    (q : SelectEnd_d D K C a θ f h) (Z : M.Models ZF) (sel : CodeSelector K C) : g = h := by
  obtain ⟨_,cut,m,c⟩ := p
  obtain ⟨_,cut',n,d⟩ := q
  obtain rfl := Z.1.eq_of_same_members _ _ fun x => (cut x).trans (cut' x).symm
  obtain ⟨_,_,_,eq⟩ := sel _ (fun _ l => ((cut _).mp l).1) ⟨g,m⟩
  exact (eq _ m c).trans (eq _ n d).symm

theoremₛ Space.inclusion (bound : Space D N W K) (st : Stage Z D N)
    (cn : M.mem c N) (bc : M.mem b c) : ∃ g, Inclusion_d D b c g := by
  have bn := st.down cn bc
  obtain ⟨_,_,cb⟩ := st.cell bn
  obtain ⟨_,h,fix⟩ := st.fixed_map (Initial.inclusions st) cn bc cb
  obtain ⟨g,_,m,l⟩ := bound.left st cn h
  exact ⟨g,l.inclusion m st cn fun _ lab => fix _ (st.point bn cb lab)⟩

theoremₛ Space.selectEnd (bound : Space D N W K) (st : Stage Z D N)
    (sel : CodeSelector K C) (tn : M.mem θ N) (ab : M.mem a b) (bt : M.mem b θ)
    (ef : Embedding_d D a b f) : ∃ g, SelectEnd_d D K C a θ f g := by
  obtainₛ P, cut := ⟪q ∈ K | Embedding_d(D,a,θ,q) ∧ Prolong_d(D,a,f,q)⟫
  have an' := st.down (st.down tn bt) ab
  obtain ⟨r,inc⟩ := bound.inclusion st tn bt
  obtain ⟨q,qk,e,v⟩ := bound.multiply st an' tn ef inc.1
  obtain ⟨g,h,p,_⟩ := sel P (fun _ l => ((cut _).mp l).1)
    ⟨q,(cut _).mpr ⟨qk,e,inc.prolong ef v (st.ord.mem an')⟩⟩
  exact ⟨g,P,cut,h,p⟩

set_predicate CloseAt_d / morassTwoCloseAt_m (D U K C θ i j g) in M :=
  ⟪∃ a A f, Cell_d(U,i,a,A) ∧ Leg_d(U,i,j,f) ∧ SelectEnd_d(D,K,C,a,θ,f,g)⟫

set_predicate DirectMap_d / morassTwoDirectMap_m (D U K C H θ i g) in M :=
  ⟪∃ j ∈ H, CloseAt_d(D,U,K,C,θ,i,j,g)⟫

set_predicate CofinalRows_d / morassTwoCofinalRows_m (U H θ) in M :=
  ⟪NarrowLevels_d(U,H,θ) ∧ ∀ y ∈ θ, ∃ k ∈ H, ∃ a A, Cell_d(U,k,a,A) ∧ y ∈ a⟫

structure DirectUpper (Z : M.Models ZF) (D N U H θ W K C : M.Domain) : Prop where
  stage : Stage Z D N
  tn : M.mem θ N
  lim : M.IsLimitOrdinal H
  old : Stages_d D U H
  spans : Spans_d D U H
  cofinal : CofinalRows_d U H θ
  direct : ∀ {x f}, Map_d D x θ f → OldMap_d D θ x f
  bound : Space D N W K
  sel : CodeSelector K C

namespace DirectUpper
variable (ctx : DirectUpper Z D N U H θ W K C)
include ctx

theoremₛ down (jh : M.mem j H) (ij : M.mem i j) : M.mem i H :=
  ctx.lim.1.transitive _ jh _ ij

theoremₛ ot : M.IsOrdinal θ := ctx.stage.ord.mem ctx.tn

theoremₛ small (jh : M.mem j H) (c : Cell_d U j a A) : M.mem a θ := ctx.cofinal.1 _ jh _ _ c

theoremₛ pair (jh : M.mem j H) (ij : M.mem i j)
    (ci : Cell_d U i a A) (cj : Cell_d U j b B) : Lefts_d D U i j a b :=
  ctx.spans _ jh _ ij _ _ _ _ ci cj

theoremₛ extend (jh : M.mem j H) (ci : Cell_d U i a A) (p : Leg_d U i j f) :
    ∃ g, DirectMap_d D U K C H θ i g ∧ Prolong_d D a f g := by
  obtain ⟨_,_,cj⟩ := ctx.old.1.cell jh
  obtain ⟨g,q⟩ := ctx.bound.selectEnd ctx.stage ctx.sel ctx.tn (ctx.pair jh p.1 ci cj).1
    (ctx.small jh cj) ((ctx.old.row jh cj).map ci p)
  exact ⟨g,⟨j,jh,a,A,f,ci,p,q⟩,q.read.2.2⟩

theoremₛ idx (p : DirectMap_d D U K C H θ i g) : M.mem i H := by
  obtain ⟨_,jh,_,_,_,_,n,_⟩ := p
  exact ctx.down jh n.1

theoremₛ origin (ci : Cell_d U i a A) (p : DirectMap_d D U K C H θ i g) :
    ∃ j, M.mem j H ∧ ∃ f, Leg_d U i j f ∧ Prolong_d D a f g := by
  have ih := ctx.idx p
  obtain ⟨j,jh,_,_,f,c,l,e⟩ := p
  obtain ⟨rfl,_⟩ := ctx.old.1.eq ih ci c
  exact ⟨j,jh,f,l,e.read.2.2⟩

theoremₛ map (ci : Cell_d U i a A) (p : DirectMap_d D U K C H θ i g) :
    Embedding_d D a θ g := by
  have ih := ctx.idx p
  obtain ⟨_,_,_,_,_,c,_,e⟩ := p
  obtain ⟨rfl,_⟩ := ctx.old.1.eq ih ci c
  exact e.read.2.1

theoremₛ registry :
    ∃ F, ∀ i g, Rd_entry_d i g F ↔ DirectMap_d D U K C H θ i g := by
  let I := pairs Z
  obtainₛ Y, add := ⟪H ∪ K⟫
  obtainₛ F, _graph, read := ⟪i, g ∈ Y | DirectMap_d(D,U,K,C,H,θ,i,g)⟫ using I
  refine ⟨F,fun i g => (read i g).trans ⟨fun h => h.2.2,fun m => ?_⟩⟩
  refine ⟨(add _).mpr (.inl (ctx.idx m)),(add _).mpr (.inr ?_),m⟩
  obtain ⟨_,_,_,_,_,_,_,s⟩ := m
  exact s.read.1

end DirectUpper

end InfinitaryCombinatorics.Jensen.MorassTwo
