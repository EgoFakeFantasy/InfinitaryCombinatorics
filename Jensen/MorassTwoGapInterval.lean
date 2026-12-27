import MorassTwoGapProjection

/-! # Detecting later jumps in each earlier terminal arrow

A record above an earlier source need not have its support in the
image of that source. The first source point crossing the support
produces a gap value in the closed interval up to the target.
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

theoremₛ GapRecord_d.interval (r : GapRecord_d D U V H p z i e u)
    (ctx : LimitProjection Z D N U V H L θ) (anc : Ancestors_d V H z p)
    (ji : M.mem j i) (leg : Map_d V j H f) (wz : Rd_entry_d w z f) :
    ∃ d y, Rd_entry_d d y f ∧ ArrowGap_d f d ∧ Le_d e y ∧ Le_d y z := by
  obtain ⟨_,x,c,m,_,xz,ce,cx,gap⟩ := r.terminal ctx anc
  have st := ctx.top
  have hl := ctx.hl
  obtain ⟨_,g,a,b,mul⟩ := st.factor hl ji m.1 leg
  obtain ⟨_,wx,q⟩ := st.mid hl a b leg mul wz
  obtain rfl := st.uniq hl ⟨_,m,xz⟩ ⟨_,b,q⟩
  have ce' : Rd_entry_d c e g := by
    rcases cx with rfl|lt
    · exact (st.value hl m xz ce) ▸ q
    exact (st.agree hl m b xz q).2 _ lt _ ce
  have il := st.down hl m.1
  obtain ⟨_,_,cj⟩ := st.cell (st.down hl leg.1)
  obtain ⟨_,_,ci⟩ := st.cell il
  obtain ⟨_,ch⟩ := ctx.last
  exact (gap.transfer st hl m b ce ce').crossing Z (st.arrow il cj ci a)
    (st.arrow hl ci ch b) (st.arrow hl cj ch leg) (st.row il ci).1 ctx.target mul ce' wx q cx

end InfinitaryCombinatorics.Jensen.MorassTwo
