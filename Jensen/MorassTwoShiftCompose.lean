import MorassTwoShiftAction

/-! # Multiplication of the horizontal actions of upper shifts

Compose the two ordinary arrows and separately compose the upper
embeddings. Naturality at the moving level identifies the result.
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

theoremₛ ShiftAction_d.compose (m : ShiftAction_d D U i x j y f)
    (n : ShiftAction_d D U j y k z g) (ctx : UpperDiagram Z D N U H)
    (kh : M.mem k H) :
    ∃ h, ShiftAction_d D U i x k z h ∧ Product_d f g h := by
  have zn := n.dest ctx kh
  have yn := ctx.low.down zn n.2.1.1
  have s := m.1.compose n.1 ctx kh m.2.1.1
  obtain ⟨_,_,ci,xa⟩ := m.1.at_rows.2.1
  obtain ⟨_,_,ck⟩ := ctx.stages.1.cell kh
  obtain ⟨_,a,_,p,l,r⟩ := m
  obtain ⟨_,b,_,q,t,d⟩ := n
  obtain ⟨h,c,mul⟩ := ctx.low.compose zn a b
  obtain ⟨w,v,up⟩ := ((ctx.stages.row kh ck).triple p.1 q.1 ci).1 _ _ p q
  refine ⟨h,⟨s,c,w,v,up.1 _ _ _ (.inr xa) l t,?_⟩,mul⟩
  intro u z' lab uz
  obtain ⟨_,uv,vz⟩ := ctx.low.mid zn a b c mul uz
  exact up.2.1 _ _ _ _ _ (.inr xa) lab l (r _ _ lab uv)
    (d _ _ (ctx.low.bounds yn a uv).2 vz)

theoremₛ ShiftAction_d.product (m : ShiftAction_d D U i x j y f)
    (n : ShiftAction_d D U j y k z g) (w : ShiftAction_d D U i x k z h)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H) : Product_d f g h := by
  obtain ⟨_,t,mul⟩ := m.compose n ctx kh
  exact t.unique w ctx kh ▸ mul

theoremₛ Shift_d.acts (h : Shift_d U H N J P)
    (ctx : UpperDiagram Z D N U H) (tab : ShiftTable_d D N U P S R)
    (ix : Rd_entry_d i x P) (jy : Rd_entry_d j y P) (r : Map_d R x y f) :
    ShiftAction_d D U i x j y f := by
  obtain ⟨_,_,_,_,_,d,e,_,l,t⟩ := (tab.2 _ (h.1.1.fn.bound_l jy).2 _ _).mp r
  obtain rfl := h.1.source Z ctx.ord ix d
  obtain rfl := h.1.source Z ctx.ord jy e
  exact ⟨h.2 _ _ _ _ ix jy l.1,t.2.2.1,_,l,t.2.1,t.2.2.2.2⟩

theoremₛ ShiftAction_d.register (m : ShiftAction_d D U i x j y f)
    (ctx : UpperDiagram Z D N U H) (tab : ShiftTable_d D N U P S R)
    (jh : M.mem j H) (ix : Rd_entry_d i x P) (jy : Rd_entry_d j y P) :
    Map_d R x y f := by
  obtain ⟨_,_,_,_,ci,l,t⟩ := m.1.pivot ctx jh m.2.1.1
  have m' : ShiftAction_d D U i x j y _ := ⟨m.1,t.2.2.1,_,l,t.2.1,t.2.2.2.2⟩
  have r := (tab.2 _ (m.dest ctx jh) _ _).mpr ⟨i,j,_,_,_,ix,jy,ci,l,t⟩
  exact m'.unique m ctx jh ▸ r

end InfinitaryCombinatorics.Jensen.MorassTwo
