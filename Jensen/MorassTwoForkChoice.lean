import MorassTwoBottomPivot

/-! # One horizontal move followed by inclusions

A single arrow serves the entire row. Its factor after the first
new fork is the inclusion, even when the next upper width lies far
beyond the fork. We retain the original graph as the other option.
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


set_predicate ForkChoice_d / morassTwoForkChoice_m (D i a b s q t) in M :=
  ⟪Map_d(D,i,b,s) ∧ Map_d(D,i,b,t) ∧
    ∃ u A p r f, Cell_d(D,a,u,A) ∧ rd_entry0_sat_l(q,p,s) ∧ Critical_d(D,a,p) ∧
      Formula.satisfies_isSuccessor_iff(r,a) ∧ Le_d(r,b) ∧
      Map_d(D,a,r,f) ∧ Fixed_d(p,f) ∧ rd_entry0_sat_l(p,u,f) ∧
      Map_d(D,a,b,f) ∧ Product_d(s,f,t) ∧ Pushed_d(s,t,q,u) ∧
      (Straight_d(s,p) → Straight_d(t,u))⟫

theoremₛ Critical_d.fork_choice (crit : Critical_d D a p) (st : Stage Z D K)
    (bk : M.mem b K) (ab : M.mem a b) (src : Map_d D i a s) (qp : Rd_entry_d q p s) :
    ∃ t, ForkChoice_d D i a b s q t := by
  have ak := st.down bk ab
  obtain ⟨r,u,A,g,y,ra,ca,pu,m,fix,py,out⟩ := id crit
  have rb := Le_d.succ_le Z ra (KP.successor_isOrdinal (ZF.modelsKP Z) (st.ord.mem ak) ra)
    (st.ord.mem bk) ab
  have rk := rb.inside st.ord bk
  obtain ⟨v,B,cr⟩ := st.cell rk
  have idx : SplitIndex_d D a r u p := ⟨pu,g,y,m,fix,py,out⟩
  obtain ⟨_,f,fork⟩ := idx.branches st rk ra ca cr
  obtain ⟨t,mt,pr⟩ := st.compose rk src fork.right
  obtain ⟨w,C,ci⟩ := st.cell (st.down ak src.1)
  have as' := st.arrow ak ci ca src
  have at' := st.arrow rk ci cr mt
  have inc := Initial.inclusions st
  have lift {j h : M.Domain} (leg : Map_d D j r h) : Map_d D j b h := by
    rcases rb with rfl|l
    · exact leg
    exact st.raise_map inc bk l leg
  exact ⟨t,st.raise_map inc bk ab src,lift mt,u,A,p,r,f,ca,qp,crit,ra,rb,
    fork.right,fork.shift.fix,fork.shift.first_value Z,lift fork.right,pr,
    fork.shift.push Z (st.row (st.down ak src.1) ci).1 as' at' qp pr,
    fork.shift.straight_push Z as' at' pr⟩

theoremₛ TowerStep_d.fork_choice
    (step : TowerStep_d (pairs Z) κ D N U H j a e f E K T L b m)
    (src : Tower_d (pairs Z) κ D N U H j a) (zero : ∀ x, ¬ M.mem x e)
    (entry : Rd_entry_d e p f) (leg : Map_d D i a s) (qp : Rd_entry_d q p s) :
    ∃ t, ForkChoice_d E i a b s q t := by
  have crit := step.1.pivot_at zero entry
  obtain ⟨⟨ab,_,kb,ok,d,cp,_⟩,_⟩ := step
  exact crit.fork_choice (show Stage Z E K from ⟨ok,d⟩) kb.predecessor_mem ab
    (cp.leg src.2.1.predecessor_mem leg) qp

end InfinitaryCombinatorics.Jensen.MorassTwo
