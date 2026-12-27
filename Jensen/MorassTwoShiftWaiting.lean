import MorassTwoSiteLaw

/-! # Holding a coordinate fixed before its next move

Through unrelated stages one can retain the entire old source
segment on a left branch. Restricting the later shift along this
branch retains its horizontal action and its single gap.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

theoremₛ SingleGap_d.shorten (q : SingleGap_d g x y)
    (oa : M.IsOrdinal a) (xa : M.mem x a) (af : Arrow_d a b f)
    (ag : Arrow_d c b g)
    (copy : ∀ i u, Rd_entry_d i u f → Rd_entry_d i u g) : SingleGap_d f x y := by
  have hit {i u} (ia : M.mem i a) (e : Rd_entry_d i u g) : Rd_entry_d i u f := by
    obtain ⟨_,p⟩ := af.get ia
    exact ag.eq (copy _ _ p) e ▸ p
  refine ⟨fun _ l => hit (oa.transitive _ xa _ l) (q.1 _ l),hit xa q.2.1,?_⟩
  rintro i ⟨u,e,t,l,gap⟩
  have ia := (af.fn.bound_l e).1
  exact q.2.2 i ⟨u,copy _ _ e,t,l,fun _ m _ d =>
    gap _ m _ (hit (oa.transitive _ ia _ m) d)⟩

theoremₛ ShiftLeg_d.wait (n : ShiftLeg_d U j k x y)
    (ctx : UpperDiagram Z D N U H) (sp : Spans_d D U H) (kh : M.mem k H)
    (ij : M.mem i j) (point : Pt_d U i x) : ShiftLeg_d U i k x y := by
  obtain ⟨a,A,ci,xa⟩ := point
  obtain ⟨b,B,c,C,_,_,cj,ck,l,lev,g⟩ := n
  have jh := ctx.ord.transitive _ kh _ l.1
  have oa := ctx.stages.ord (ctx.ord.transitive _ jh _ ij) ci
  obtain ⟨_,m,left⟩ := (sp _ jh _ ij _ _ _ _ ci cj).inclusion ctx.low
    (ctx.bound _ jh _ _ cj) (ctx.stages.row jh cj) ci
  have row := ctx.stages.row kh ck
  obtain ⟨_,w,s⟩ := (row.triple ij l.1 ci).1 _ _ m l
  have em := row.map ci w
  obtain ⟨_,f⟩ := em.level_map Z oa (ctx.stages.ord kh ck)
  refine ⟨a,A,c,C,_,_,ci,ck,w,f,g.shorten oa xa f.1 lev.1 ?_⟩
  intro t u e
  have ta := (f.1.fn.bound_l e).1
  obtain ⟨_,r⟩ := lev.1.get ((ctx.stages.ord jh cj).transitive _ (sp _ jh _ ij _ _ _ _ ci cj).1 _ ta)
  exact em.level_eq (.inr ta)
    (s.1 _ _ _ (.inr ta) (left.2.1 _ ta) (lev.level r)) (f.level e) ▸ r

theoremₛ ShiftAction_d.wait (n : ShiftAction_d D U j x k y f)
    (ctx : UpperDiagram Z D N U H) (sp : Spans_d D U H) (kh : M.mem k H)
    (ij : M.mem i j) (point : Pt_d U i x) : ShiftAction_d D U i x k y f := by
  refine ⟨n.1.wait ctx sp kh ij point,n.2.1,?_⟩
  obtain ⟨_,_,ci,xa⟩ := point
  obtain ⟨_,l,yv,e⟩ := n.2.2
  have jh := ctx.ord.transitive _ kh _ l.1
  obtain ⟨_,_,cj⟩ := ctx.stages.1.cell jh
  obtain ⟨_,_,ck⟩ := ctx.stages.1.cell kh
  obtain ⟨_,m,left⟩ := (sp _ jh _ ij _ _ _ _ ci cj).inclusion ctx.low
    (ctx.bound _ jh _ _ cj) (ctx.stages.row jh cj) ci
  obtain ⟨_,w,s⟩ := ((ctx.stages.row kh ck).triple ij l.1 ci).1 _ _ m l
  refine ⟨_,w,s.1 _ _ _ (.inr xa) (left.2.1 _ xa) yv,?_⟩
  intro u v lab uv
  exact s.2.1 _ _ _ _ _ (.inr xa) lab (left.2.1 _ xa)
    (left.2.2.1 _ _ (.inr xa) lab) (e _ _ lab uv)

theoremₛ Change_d.wait (n : Change_d D U j x f k y g t)
    (ctx : UpperDiagram Z D N U H) (sp : Spans_d D U H) (kh : M.mem k H)
    (ij : Le_d i j) (point : Pt_d U i x) : Change_d D U i x f k y g t := by
  rcases ij with rfl|ij
  · exact n
  obtain ⟨_,a,b⟩ := n
  exact ⟨_,a.wait ctx sp kh ij point,b⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
