import MorassTwoPanelRows
import MorassTwoAtlasFork

/-! # Recognizing both branches at a visible successor

Simultaneous representatives of adjacent levels are adjacent.
Strict order between the two values at a critical point identifies
the inclusion and the splitting arrow at every later stage.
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


namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ adjacent (r : Rect_d V i a b H x y) (s : M.SuccessorOf y x) :
    M.SuccessorOf b a := by
  have ab := (ctx.top.rect_le ctx.hl r).mpr s.predecessor_mem
  have ob := ctx.low.ord.mem (ctx.original r.right)
  obtain ⟨f,h,l,k⟩ := r
  intro t
  constructor
  · intro tb
    rcases ob.compare_eq_l Z.1 tb ab with rfl|ta|at₀
    · exact .inr fun _ => Iff.rfl
    · exact .inl ta
    obtain ⟨w,A,c,bw⟩ := (ctx.top.bounds ctx.hl h k).1
    have tw := (ctx.top.row (ctx.top.down ctx.hl h.1) c).1.transitive _ bw _ tb
    obtain ⟨z,m⟩ := ctx.top.get ctx.hl h ⟨_,_,c,tw⟩
    have xz := (ctx.top.strict ctx.hl h l m).mp at₀
    have zy := (ctx.top.strict ctx.hl h m k).mp tb
    have ox := ctx.target.mem (ctx.terminal ⟨_,h,l⟩)
    exact ((show Le_d z x from pred_cases Z s zy).not_lt Z ox xz).elim
  rintro (ta|eq)
  · exact ob.transitive _ ab _ ta
  exact (Z.1.eq_of_same_members _ _ eq).symm ▸ ab

theoremₛ see_pair (xt : M.mem x θ) (yt : M.mem y θ) (ih : M.mem i H) :
    ∃ j, M.mem i j ∧ ∃ a b, Rect_d V j a b H x y := by
  obtain ⟨_,c⟩ := ctx.last
  exact Ancestors_d.common ctx.top ctx.hl ctx.lim ih ⟨_,_,c,xt⟩ ⟨_,_,c,yt⟩

end LimitProjection

theoremₛ branches_at (st : Stage Z D N) (bn : M.mem b N) (next : M.SuccessorOf b a)
    (ca : Cell_d D a w A) (crit : Critical_d D a u) (l : Leg_d D a b e) (r : Leg_d D a b f)
    (lo : Rd_entry_d u v e) (hi : Rd_entry_d u z f) (vz : M.mem v z) :
    Fixed_d w e ∧ Fixed_d u f ∧ ¬ M.mem z w := by
  obtain ⟨_,_,_,_,_,s,c,h,t,fix,d,out⟩ := crit
  obtain rfl := same_successor Z next s
  obtain ⟨rfl,rfl⟩ := st.diag.1.eq (st.down bn l.1) ca c
  have incl := smaller_fixed st bn next ca l r lo hi vz
  have ne : e ≠ f := by
    rintro rfl
    exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (st.value bn l lo hi ▸ vz)
  rcases lower_fork_cases st bn next l r ne t with rfl|rfl
  · exact (out (st.value bn l (incl _ h) d ▸ h)).elim
  obtain rfl := st.value bn r hi d
  exact ⟨incl,fix,out⟩

namespace RankedLimit
variable (ctx : RankedLimit Z D N U V H L θ R)
include ctx

theoremₛ critical_later (s : Edge_d V i a H x) (t : Edge_d V j b H x)
    (ij : M.mem i j) (crit : Critical_d D a u) (r : AtRow_d R x i u p) :
    ∃ v, Critical_d D b v ∧ AtRow_d R x j v p := by
  obtain ⟨_,m₀⟩ := ctx.path (ctx.terminal s)
  obtain ⟨m,h,v⟩ := (ctx.along m₀).lift (m₀.hit ctx.top ctx.hl s) (m₀.hit ctx.top ctx.hl t) ij
  obtain ⟨_,_,ci,l⟩ := ctx.early s
  obtain ⟨_,_,cj,_⟩ := ctx.early t
  have full := (ctx.up.row t.lt cj).map ci h
  obtain ⟨_,_,d,_⟩ := full.fn.point (.inr l) v (ctx.source s r)
  exact ⟨_,full.2.1.2.2.2 _ _ _ _ l crit v d,ctx.follow s t h v r d⟩

end RankedLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
