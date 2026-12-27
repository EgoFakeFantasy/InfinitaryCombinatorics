import MorassTwoClockRows

/-! # Every connecting arrow gives the prescribed pullback

Cancel the final square using injectivity on the label side.
The remaining square is a pullback for all compatible arrows,
including ones with different unmarked tails.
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

theoremₛ MarkPullback_d.cancel (outside : MarkPullback_d r f h d)
    (right : MarkPullback_d s g h n)
    (Z : M.Models ZF) (ob : M.IsOrdinal β)
    (at' : Arrow_d σ β t) (as' : Arrow_d β γ s)
    (ar : Arrow_d σ γ r) (ag : Arrow_d β v g)
    (am : Arrow_d u v m) (an' : Arrow_d v w n)
    (upper : Product_d t s r) (lower : Product_d m n d) : MarkPullback_d t f g m := by
  constructor
  · intro i x j y ix ij xy
    obtain ⟨_,jk⟩ := as'.get (at'.fn.bound_l ij).2
    obtain ⟨_,yz⟩ := an'.get (am.fn.bound_l xy).2
    have kz := outside.1 _ _ _ _ ix (upper _ _ _ ij jk) (lower _ _ _ xy yz)
    obtain ⟨_,e,v⟩ := right.2 _ _ _ yz kz
    exact as'.inj Z ob v jk ▸ e
  intro x j y xy jy
  obtain ⟨_,yz⟩ := an'.get (am.fn.bound_l xy).2
  have jb := (ag.fn.bound_l jy).1
  obtain ⟨_,jk⟩ := as'.get jb
  obtain ⟨_,ix,ik⟩ := outside.2 _ _ _ (lower _ _ _ xy yz) (right.1 _ _ _ _ jy jk yz)
  obtain ⟨_,ij,v⟩ := upper.middle at'.fn as'.fn ar.fn ik
  exact ⟨_,ix,as'.inj Z ob v jk ▸ ij⟩

theoremₛ ClockDiagram.link (w₀ : ClockDiagram Z κ θ γ Γ C F N ξ d q p t)
    (r₀ : ClockRow_d C κ F ξ d p t i r) (s₀ : ClockRow_d C κ F ξ d p t j s)
    (ia : Rd_entry_d i a p) (jb : Rd_entry_d j b p)
    (m₀ : Map_d C i j m) (n₀ : StemLeg_d F κ ξ d a b n) : MarkPullback_d m r s n := by
  have st := w₀.ctx.st
  have ξn := w₀.ctx.ξn
  have last := w₀.plan.1.predecessor_mem
  have plan := w₀.plan.2.2.1
  have jk := (w₀.clock.1.fn.bound_l jb).1
  have ik := (w₀.clock.1.fn.bound_l ia).1
  have jg := plan.1.transitive _ last _ jk
  obtain ⟨_,_,ci⟩ := w₀.plan.2.1.rows.cell ik
  obtain ⟨_,_,cj⟩ := w₀.plan.2.1.rows.cell jk
  obtain ⟨_,ck⟩ := w₀.plan.2.2.2
  obtain ⟨_,u⟩ := plan.leg last jk
  obtain ⟨_,v⟩ := plan.leg last ik
  obtain ⟨_,_,_,tail,_⟩ := (Stem_d.last w₀.leg).factor st ξn
    (w₀.clock.2.1 _ _ jb) (w₀.clock.1.fn.bound_l jb).2
  obtain ⟨_,whole,prod⟩ := st.compose ξn n₀.1 tail.1
  obtain ⟨_,outside⟩ := w₀.read r₀ ia ci v (n₀.compose tail st ξn w₀.leg whole prod)
  obtain ⟨⟨_,_,cb,as'⟩,right⟩ := w₀.read s₀ jb cj u tail
  have bn := st.down ξn tail.1.1
  obtain ⟨_,_,ca⟩ := st.cell (st.down bn n₀.1.1)
  obtain ⟨_,_,cx⟩ := st.cell ξn
  exact outside.cancel right Z (w₀.ok.mem (w₀.plan.2.1.small jk cj))
    (plan.arrow jg ci cj m₀) (plan.arrow last cj ck u) (plan.arrow last ci ck v)
    as' (st.arrow bn ca cb n₀.1) (st.arrow ξn cb cx tail.1)
    (plan.product last m₀ u v) prod

end InfinitaryCombinatorics.Jensen.MorassTwo
