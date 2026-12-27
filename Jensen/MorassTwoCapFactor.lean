import MorassTwoCapUnion

/-! # Factoring through the immediate predecessor

A label below b forces every ordinary value to be below b. Even
if an ordinary factorization used the shifted branch, replace its
last factor by the inclusion. For a label at or above b, use it on
the inclusion or pull it back along the shift.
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

namespace CapRows
variable (ctx : CapRows Z D N U V H W K)
include ctx

theoremₛ factor_last (kh : M.mem k H) (s : M.SuccessorOf k j)
    (ij : M.mem i j) (ci : Cell_d V i a A) (l : Leg_d U i k m) :
    ∃ p q, Leg_d U i j p ∧ Leg_d U j k q ∧ Vertical_d D a p q m := by
  have jk := s.predecessor_mem
  have jh := ctx.st.down kh jk
  obtain ⟨b,_,cj⟩ := ctx.st.cell jh
  obtain ⟨_,_,ck⟩ := ctx.st.cell kh
  obtain ⟨_,idx⟩ := split_index ctx.st kh s cj
  obtain ⟨inc,mov,br⟩ := idx.branches ctx.st kh s cj ck
  obtain ⟨h,t,hm,d⟩ := ctx.read kh ci ck l
  obtain ⟨f,g,p,r,prod⟩ := ctx.st.factor kh ij jk hm
  have af := ctx.st.arrow jh ci cj p
  have ai := ctx.st.arrow kh cj ck br.left
  have sh := br.shift
  by_cases bt : Le_d b t
  · rcases br.only _ r with eq|eq
    · subst g
      obtain ⟨_,u,e⟩ := ctx.put_full jh ci cj p
      obtain ⟨_,v,w⟩ := ctx.put kh cj ck br.left (cap_fixed ai br.fix sh.ob bt d.cap.2.1)
      exact ⟨_,_,u,v,e.vertical w d prod .top⟩
    subst g
    obtain ⟨_,_,_,e⟩ := sh.preimage Z bt d.cap.2.1
    obtain ⟨_,v,w⟩ := ctx.put_full kh cj ck br.right
    obtain ⟨_,u,r₀⟩ := ctx.pull jh ci cj p w d prod ⟨_,e⟩
    exact ⟨_,_,u,v,r₀⟩
  have tb := Le_d.lt_of_not_rev Z (d.cap.2.1.ord sh.ob) sh.oa bt
  have mul : Product_d f inc h := by
    rcases br.only _ r with eq|eq
    · subst g
      exact prod
    subst g
    intro x y z xy yz
    have yb := (af.fn.bound_l xy).2
    obtain ⟨_,yu⟩ := sh.arr.get yb
    have xu := prod _ _ _ xy yu
    have ub := sh.oa.transitive _ tb _ (d.cap.2.2 _ _ xu)
    rw [← ai.eq (br.fix _ yb) yz,(sh.initial_value Z yu ub).2]
    exact xu
  obtain ⟨_,v,w⟩ := ctx.put_full kh cj ck br.left
  obtain ⟨_,u,r₀⟩ := ctx.pull jh ci cj p w d mul ⟨_,.inl (br.fix _ tb)⟩
  exact ⟨_,_,u,v,r₀⟩

end CapRows

end InfinitaryCombinatorics.Jensen.MorassTwo
