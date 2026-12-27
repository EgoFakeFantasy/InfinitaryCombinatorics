import MorassTwoShiftStep

/-! # Composition and restriction of the selected level moves

The two upper witnesses can be composed before projecting their
levels. Any additional rows leave these comparisons intact.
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

theoremₛ ShiftLeg_d.copy (l : ShiftLeg_d U i j x y)
    (oh : M.IsOrdinal H) (jh : M.mem j H) (copy : Copies_d H U V) :
    ShiftLeg_d V i j x y := by
  obtain ⟨_,_,_,_,_,_,ci,cj,m,f,g⟩ := l
  exact ⟨_,_,_,_,_,_,(copy _ (oh.transitive _ jh _ m.1) _ _).mpr ci,(copy _ jh _ _).mpr cj,
    copy.leg jh m,f,g⟩

theoremₛ ShiftLeg_d.at_rows (l : ShiftLeg_d U i j x y) :
    M.mem i j ∧ Pt_d U i x ∧ Pt_d U j y := by
  obtain ⟨_,_,_,_,_,_,ci,cj,m,f,g⟩ := l
  have b := f.1.fn.bound_l g.2.1
  exact ⟨m.1,⟨_,_,ci,b.1⟩,_,_,cj,b.2⟩

theoremₛ ShiftLeg_d.compose (l : ShiftLeg_d U i j x y) (r : ShiftLeg_d U j k y z)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H) (xy : M.mem x y) :
    ShiftLeg_d U i k x z := by
  obtain ⟨a,A,b,B,_,_,ci,cj,m,f,s⟩ := l
  obtain ⟨_,_,c,C,_,_,cj',ck,n,g,t⟩ := r
  have jh := ctx.ord.transitive _ kh _ n.1
  obtain ⟨rfl,_⟩ := ctx.stages.1.eq jh cj cj'
  have oa := ctx.stages.ord (ctx.ord.transitive _ jh _ m.1) ci
  have ob := ctx.stages.ord jh cj
  have oc := ctx.stages.ord kh ck
  have row := ctx.stages.row kh ck
  obtain ⟨_,w,v⟩ := (row.triple m.1 n.1 ci).1 _ _ m n
  have ew := row.map ci w
  obtain ⟨_,h⟩ := ew.level_map Z oa oc
  exact ⟨a,A,c,C,_,_,ci,ck,w,h,s.compose t Z f.1 g.1 h.1 oa ob oc xy
    (f.product g h ew v)⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
