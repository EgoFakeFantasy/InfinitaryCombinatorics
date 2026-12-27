import MorassTwoCommonEntrance

/-! # Use a horizontal arrow as the next upper entrance

The input may start below any earlier endpoint. All preceding left
branches give the same pivot and the same action on incident maps.
The arrow and the right branch keep their original codes.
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


set_predicate Installed_d / morassTwoInstalled_m (D U j k l a b c i t n) in M :=
  ⟪Leg_d(D,i,b,t) ∧ Leg_d(U,k,l,n) ∧ Right_d(D,b,c,i,n) ∧ First_d(D,i,t,n) ∧
    CommonEntrance_d(D,U,j,k,l,a,b,i,t,n)⟫

theoremₛ TowerStep_d.install
    (step : TowerStep_d (pairs Z) κ D N U H k b i t E K T L c n)
    (src : Tower_d (pairs Z) κ D N U H k b) (base : Base Z ω κ)
    (jk : M.mem j k) (v : Cell_d U j a A) (ia : M.mem i a) (leg : Map_d D i b t) :
    Installed_d E T j k H a b c i t n := by
  have ctx := step.2.2.2.upper base.ord
  obtain ⟨⟨_,_,_,_,_,cp,_,_,_,rt,first⟩,lh,⟨F,up⟩,_⟩ := step
  have kh := src.2.2.2.2.2.1.predecessor_mem
  have bh := src.2.1.predecessor_mem
  have jk' := src.2.2.2.2.1.transitive _ kh _ jk
  obtain ⟨B,ck⟩ := src.2.2.2.2.2.2.2.1
  have cj' := (up.1.1 _ jk' _ _).mpr v
  have ck' := (up.1.1 _ kh _ _).mpr ck
  have hl := lh.predecessor_mem
  have kl := ctx.ord.transitive _ hl _ kh
  have m := cp.leg bh leg
  have n' := up.2.2.1
  exact ⟨m,n',rt,first,(ctx.stages.row hl up.1.last).common_entrance ctx.low
    (ctx.bound _ kl _ _ ck') jk kh cj' (ctx.spans _ kl _ jk _ _ _ _ cj' ck') n' rt ia m first⟩

theoremₛ LowerCopy.fork_choice (cp : LowerCopy Z D E N) (bn : M.mem b N)
    (ab : M.mem a b) (ch : ForkChoice_d D i a b s q t) :
    ForkChoice_d E i a b s q t := by
  obtain ⟨m,l,u,A,p,r,f,ca,qp,crit,ra,rb,mf,fix,pu,mf',pr,push,straight⟩ := ch
  exact ⟨cp.leg bn m,cp.leg bn l,u,A,p,r,f,(cp.same _ (cp.ord.transitive _ bn _ ab) _ _).mpr ca,
    qp,cp.crit bn ab crit,ra,rb,cp.leg (rb.inside cp.ord bn) mf,fix,pu,cp.leg bn mf',pr,
    push,straight⟩

theoremₛ ForkChoice_d.push_at (ch : ForkChoice_d D i a b s q t)
    (st : Stage Z D N) (an' : M.mem a N) (ca : Cell_d D a u A) : Pushed_d s t q u := by
  obtain ⟨_,_,_,_,_,_,_,v,_,_,_,_,_,_,_,_,_,r,_⟩ := ch
  obtain ⟨rfl,_⟩ := st.diag.1.eq an' ca v
  exact r

end InfinitaryCombinatorics.Jensen.MorassTwo
