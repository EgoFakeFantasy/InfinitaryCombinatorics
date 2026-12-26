import MorassTwoOldPanels
import MorassTwoAtlasOrder

/-! # Constructing the lower function registries

The registry at a new level consists of all graphs induced by
simultaneously visible endpoints. Old registries are reused verbatim,
including any entries that the diagram laws do not inspect.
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


set_predicate GeneratedPair_d / morassTwoGeneratedPair_m (D U V H R y t) in M :=
  ⟪∃ x g, kpair_sat_l(t,x,g) ∧ GeneratedLeg_d(D,U,V,H,R,x,y,g)⟫

set_predicate GeneratedCell_d / morassTwoGeneratedCell_m (D U V H R y w A) in M :=
  ⟪(OldLevel_d(U,H,y) ∧ Cell_d(D,y,w,A)) ∨
    (¬ OldLevel_d(U,H,y) ∧ (∃ T, Cell_d(R,y,w,T)) ∧
      ∀ t, t ∈ A ↔ GeneratedPair_d(D,U,V,H,R,y,t))⟫

set_predicate PanelTable_d / morassTwoPanelTable_m (D U V H θ R E) in M :=
  ⟪Table_d(E,θ) ∧ ∀ y ∈ θ, ∀ w A, Cell_d(E,y,w,A) → GeneratedCell_d(D,U,V,H,R,y,w,A)⟫

namespace RankedLimit
variable (ctx : RankedLimit Z D N U V H L θ R)
include ctx

theoremₛ registry (y : M.Domain) :
    ∃ A, ∀ t, M.mem t A ↔ GeneratedPair_d D U V H R y t := by
  let I := pairs Z
  obtain ⟨W,bound⟩ := path_bound Z R
  obtainₛ X, cart := ⟪W × W⟫ using I
  obtainₛ P, maps := ⟪𝒫(X)⟫
  obtainₛ B, pool := ⟪θ × P⟫ using I
  obtainₛ A, cut := ⟪t ∈ B | GeneratedPair_d(D,U,V,H,R,y,t)⟫
  refine ⟨A,fun t => (cut t).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨x,g,k,_,_,_,_,l⟩ := h
  obtain ⟨_,_,_,_,cx,cy,m⟩ := l.2.1
  refine (pool _).mpr ⟨x,ctx.terminal l.src.rect.left,g,(maps _).mpr ?_,k⟩
  intro r rg
  obtain ⟨p,hp,q,hq,t⟩ := m.fn.1 _ rg
  exact (cart _).mpr ⟨p,bound _ _ ⟨_,_,cx,hp⟩,q,bound _ _ ⟨_,_,cy,hq⟩,t⟩

theoremₛ make_cell (yt : M.mem y θ) : ∃ w A, GeneratedCell_d D U V H R y w A := by
  rcases Classical.em (OldLevel_d U H y) with o|o
  · obtain ⟨_,_,c⟩ := ctx.low.cell (ctx.old_bound o)
    exact ⟨_,_,.inl ⟨o,c⟩⟩
  obtain ⟨_,_,c⟩ := ctx.get_row yt
  obtain ⟨_,r⟩ := ctx.registry y
  exact ⟨_,_,.inr ⟨o,⟨_,c⟩,r⟩⟩

theoremₛ same_generated (yt : M.mem y θ) (s : GeneratedCell_d D U V H R y w A)
    (t : GeneratedCell_d D U V H R y v B) : w = v ∧ A = B := by
  rcases s with ⟨o,c⟩|⟨o,⟨_,c⟩,r⟩ <;> rcases t with ⟨d,e⟩|⟨d,⟨_,e⟩,s⟩
  · exact ctx.low.diag.1.eq (ctx.old_bound o) c e
  · exact (d o).elim
  · exact (o d).elim
  exact ⟨(ctx.cols.1.eq yt c e).1,Z.1.eq_of_same_members _ _ fun t => (r t).trans (s t).symm⟩

theoremₛ build_table : ∃ E, PanelTable_d D U V H θ R E := by
  let I := pairs Z
  obtainₛ X, _range, E, fn, read := ⟪y ∈ θ ↦ z | ∃ w A,
    kpair_sat_l(z,w,A) ∧ GeneratedCell_d(D,U,V,H,R,y,w,A)⟫ using I
  case total =>
    intro y yt
    obtain ⟨w,A,c⟩ := ctx.make_cell yt
    obtain ⟨_,t⟩ := I.total w A
    exact ⟨_,_,_,t,c⟩
  case unique =>
    rintro y yt z z' ⟨_,_,q,c⟩ ⟨_,_,u,d⟩
    obtain ⟨rfl,rfl⟩ := ctx.same_generated yt c d
    exact kpair_unique_l M Z.1 q u
  have e {y w A} (c : Cell_d E y w A) : GeneratedCell_d D U V H R y w A := by
    obtain ⟨_,t,h⟩ := c
    obtain ⟨_,_,_,q,m⟩ := (read _ _).mp t
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h q
    exact m
  refine ⟨E,⟨?_,fun _ yt _ _ _ _ a b => ctx.same_generated yt (e a) (e b)⟩,fun _ _ _ _ => e⟩
  intro y yt
  obtain ⟨_,_,t⟩ := fn.2.2 _ yt
  obtain ⟨_,w,A,q,_⟩ := (read _ _).mp t
  exact ⟨w,A,_,t,q⟩

end RankedLimit

structure PanelLimit (Z : M.Models ZF) (D N U V H L θ R E : M.Domain) : Prop
    extends RankedLimit Z D N U V H L θ R where
  table : PanelTable_d D U V H θ R E

end InfinitaryCombinatorics.Jensen.MorassTwo
