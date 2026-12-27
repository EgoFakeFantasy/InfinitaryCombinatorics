import MorassTwoChangeRoom

/-! # The transition law for marked shifts

The same horizontal action carries every old mark. A prescribed
product of comparisons is realized by the composite upper leg,
with both its range bound and gap calculation intact.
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

theoremₛ Change_d.compose (p₀ : Change_d D U i x f j y g t)
    (q₀ : Change_d D U j y g k z h s) (ctx : UpperDiagram Z D N U H)
    (kh : M.mem k H) (mf : RowMark_d D x σ f)
    (ob : M.IsOrdinal β) (oc : M.IsOrdinal γ)
    (at' : Arrow_d σ β t) (as' : Arrow_d β γ s) (ar : Arrow_d σ γ r)
    (upper : Product_d t s r) : Change_d D U i x f k z h r := by
  obtain ⟨_,m,b,p⟩ := p₀
  obtain ⟨_,n,_,q⟩ := q₀
  obtain ⟨_,d,mul⟩ := m.compose n ctx kh
  have zn := n.dest ctx kh
  have yn := ctx.low.down zn n.2.1.1
  obtain ⟨_,_,cx,af⟩ := mf
  obtain ⟨_,_,cy⟩ := ctx.low.cell yn
  obtain ⟨_,_,cz⟩ := ctx.low.cell zn
  exact ⟨_,d,b.after ctx.low zn m.2.1 n.2.1 d.2.1 mul,
    p.compose q Z ob oc (ctx.low.row yn cy).1 (ctx.low.row zn cz).1 af at' as' ar
      (ctx.low.arrow yn cx cy m.2.1) (ctx.low.arrow zn cy cz n.2.1)
      (ctx.low.arrow zn cx cz d.2.1) upper mul⟩

theoremₛ Tower_d.reset_next (src : Tower_d (pairs Z) κ D N U H i a)
    (base : Base Z ω κ) :
    ∃ E K V L b, Tower_d (pairs Z) κ E K V L H b ∧ Keeps_d D U i E V ∧
      M.mem a b ∧ BottomMove_d V i H := by
  obtain ⟨_,ea,zero⟩ := src.bottom base
  obtain ⟨_,l⟩ := Initial.some_map (src.upper base.ord).low src.2.1.predecessor_mem ea
  obtain ⟨_,_,_,_,_,_,step⟩ := src.step base l
  exact ⟨_,_,_,_,_,step.2.2.2,step.keeps src,step.1.1,step.bottom_move src zero⟩

theoremₛ UpperDiagram.right_action (ctx : UpperDiagram Z D N U H)
    (lh : M.mem l H) (jk : M.mem j k) (cj : Cell_d U j a A)
    (ck : Cell_d U k b B) (cl : Cell_d U l c C) (n₀ : Leg_d U k l n)
    (rt : Right_d D b c x n) (xa : M.mem x a) (d : Map_d D x b m)
    (first : First_d D x m n) : ShiftAction_d D U j x l b m := by
  have kh := ctx.ord.transitive _ lh _ n₀.1
  have s := ctx.right_shift lh jk cj ck cl n₀ rt xa
  have left := ctx.spans _ kh _ jk _ _ _ _ cj ck
  obtain ⟨_,_,_,_,e,_,p⟩ := ((ctx.stages.row lh cl).common_entrance
    ctx.low (ctx.bound _ kh _ _ ck) jk n₀.1 cj left n₀ rt xa d first).1
  exact ⟨s,d,_,e,p.1.2.1,p.1.2.2.2.2⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
