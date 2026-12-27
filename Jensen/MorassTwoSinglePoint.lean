import MorassTwoSingleGuide

/-! # Reading the moving coordinate in the terminal row

The image of the marked coordinate is exactly the old supremum.
Every smaller ordinal is already fixed at a late mark. Conversely
every predecessor of the image is read through a later marked leg.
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

namespace SingleMotion_d
variable (motion : SingleMotion_d V H N J P) (tab : MotionTable_d V H P R)
  (out : CompletedTransport Z V H J R F L K)
include motion tab out

theoremₛ below (r : Rd_entry_d i f K) (ix : Rd_entry_d i x P) : Fixed_d x f := by
  obtain ⟨_,_,c,a⟩ := motion.2.1 _ _ ix
  intro t tx
  apply out.fixed r ⟨_,_,c,(out.row (out.sub _ (out.marked r)) c).1.transitive _ a _ tx⟩
  intro j b g m
  obtain ⟨_,jy⟩ := motion.1.1.get b
  exact (motion.step tab m ix jy).1 _ tx

theoremₛ terminal (n : M.IsOrdinal N) (r : Rd_entry_d i f K)
    (ix : Rd_entry_d i x P) : SingleGap_d f x N := by
  have st := out.front
  have hl := out.tj
  have a := out.marked r
  obtain ⟨_,_,c,l⟩ := motion.2.1 _ _ ix
  obtain ⟨y,xy⟩ := st.get hl (out.last r) ⟨_,_,(out.keep _ (out.sub _ a) _ _).mpr c,l⟩
  have eq : y = N := by
    apply Z.1.eq_of_same_members
    intro t
    constructor
    · intro ty
      obtain ⟨j,b,g,u,s,m,d,q,mul⟩ := out.through_point r xy ty
      obtain ⟨z,jz⟩ := motion.1.1.get b
      obtain ⟨_,w,e⟩ := st.mid hl (out.earlier_map a b m) (out.last d) (out.last r) mul xy
      obtain rfl := st.value (st.down hl (out.sub _ b)) (out.earlier_map a b m) w
        (motion.step tab m ix jz).2.1
      have sz := (st.strict hl (out.last d) q e).mpr ty
      obtain rfl := st.value hl (out.last d) q (motion.below tab out d jz _ sz)
      exact n.transitive _ (motion.1.1.fn.bound_l jz).2 _ sz
    intro tn
    obtain ⟨j,_,jz,tz⟩ := motion.1.2.2.2 _ tn
    obtain ⟨k,b,ik,jk⟩ := out.high (out.sub _ a) (out.sub _ (motion.1.1.fn.bound_l jz).1)
    obtain ⟨w,kw⟩ := motion.1.1.get b
    have tw := (n.mem (motion.1.1.fn.bound_l kw).2).transitive _ ((motion.1.1.strict jz kw).mp jk) _ tz
    obtain ⟨_,g⟩ := out.pick a b ik
    obtain ⟨_,d⟩ := out.arrows.1 _ b
    obtain ⟨_,e,wy⟩ := st.mid hl (out.earlier_map a b g) (out.last d) (out.last r)
      (out.arrows.2.2.2.1 _ _ _ _ _ g d r) xy
    obtain rfl := st.value (st.down hl (out.sub _ b)) (out.earlier_map a b g) e
      (motion.step tab g ix kw).2.1
    exact (st.strict hl (out.last d) (motion.below tab out d kw _ tw) wy).mp tw
  refine ⟨motion.below tab out r ix,eq ▸ xy,?_⟩
  intro t gap
  obtain ⟨j,b,g,m,l⟩ := (out.gap_iff r).mp gap
  obtain ⟨_,jy⟩ := motion.1.1.get b
  exact (motion.step tab m ix jy).2.2 _ l

end SingleMotion_d

end InfinitaryCombinatorics.Jensen.MorassTwo
