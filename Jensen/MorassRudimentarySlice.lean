import CondenseLevels

/-! # Rudimentary closure inside a visible limit layer

Replay only the base instructions. On a limit layer the output
itself belongs to the layer, so the bounded query computes the
unrestricted operation. The slice need not be transitive.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

open YesMetaZFC.SetTheory.Internal

structure VisibleLayer (Z : M.Models ZF) (ω U X γ V N Y : M.Domain) : Prop where
  hw : M.IsOmega ω
  floor : Floor_d (pairs Z) ω U X
  layer : Layer_d (pairs Z) ω γ V N
  wg : M.mem ω γ
  lim : M.IsLimitOrdinal γ
  vu : M.mem V U
  vx : M.mem V X
  cut : Slice_d X V Y

namespace VisibleLayer
variable (ctx : VisibleLayer Z ω U X γ V N Y)
include ctx

theoremₛ access : Access Z V N Y 8 :=
  (ctx.floor.full (ctx.layer.under ctx.vu) ctx.vx ctx.cut).all Z ctx.hw
    (ctx.layer.tr ctx.hw) (ctx.layer.well ctx.hw) ctx.cut.right

theoremₛ eval (a : Fin 10) (xy : M.mem x Y) (yy : M.mem y Y)
    (f : Rd_fun_d (operation a) x y y w) : M.mem w Y := by
  obtain ⟨xx,xv⟩ := (ctx.cut _).mp xy
  obtain ⟨yx,yv⟩ := (ctx.cut _).mp yy
  obtain ⟨i,t,iv⟩ := (ctx.layer.stage ctx.hw).tag Z ctx.hw (a.val + 3)
  have wv := ctx.layer.rud ctx.hw ctx.wg ctx.lim (operation a) _ _ _ xv yv yv _ f
  have iw := num_mem_l Z.1 ctx.hw t
  refine (ctx.cut _).mpr ⟨ctx.floor.eval ctx.hw (ctx.layer.under ctx.vu) ctx.vx
    (ctx.floor.1 _ iw) xx yx ⟨iv,xv,yv,fun z => ?_⟩,wv⟩
  exact ⟨fun p => ⟨ctx.layer.tr ctx.hw _ wv _ p,(query_op Z a t).mpr ((f z).mp p)⟩,
    fun p => (f z).mpr ((query_op Z a t).mp p.2)⟩

theoremₛ kpair (xy : M.mem x Y) (yy : M.mem y Y) (k : KPair_d M w x y) :
    M.mem w Y := by
  obtain ⟨s,t,b,c,d⟩ := k
  have sy := ctx.eval (w := s) 0 xy xy fun z =>
    (b z).trans ⟨Or.inl,fun e => e.elim id id⟩
  exact ctx.eval 0 sy (ctx.eval 0 xy yy c) d

theoremₛ rud : Rd_closed_d Y := by
  intro op x y z xy yy zy w f
  cases op with
  | pair => exact ctx.eval 0 xy yy f
  | diff => exact ctx.eval 1 xy yy f
  | prod => exact ctx.eval 2 xy yy f
  | mid => exact ctx.eval 3 xy yy f
  | last => exact ctx.eval 4 xy yy f
  | union => exact ctx.eval 5 xy yy f
  | range => exact ctx.eval 6 xy yy f
  | mem => exact ctx.eval 7 xy yy f
  | fibers => exact ctx.eval 8 xy yy f
  | fiber => exact ctx.eval 9 xy yy f
  | opair =>
    obtain ⟨p,k⟩ := (pairs Z).total x y
    have kp : KPair_d M p x y := k
    obtain rfl := rd_fun_unique_l Z.1 f (rd_opair_value_l Z.1 kp)
    exact ctx.kpair xy yy kp
  | triple =>
    obtain ⟨p,k⟩ := (pairs Z).total y z
    obtain ⟨q,d⟩ := (pairs Z).total x p
    have t : Rd_triple_d q x y z := ⟨p,k,d⟩
    obtain rfl := rd_fun_unique_l Z.1 f (rd_triple_value_l Z.1 t)
    exact ctx.kpair xy (ctx.kpair yy zy k) d
  | adj =>
    obtain ⟨p,k⟩ := (pairs Z).total y z
    have kp : KPair_d M p y z := k
    have a : Pair_d M w x p := fun t => (f t).trans (or_congr Iff.rfl
      ⟨fun e => kpair_unique_l M Z.1 e kp,fun e => e.symm ▸ kp⟩)
    exact ctx.eval 0 xy (ctx.kpair yy zy kp) a

theoremₛ witness (ty : M.mem t Y) (xt : M.mem x t) : ∃ y, M.mem y Y ∧ M.mem y t := by
  have eq : x ≠ t := fun h => KP.mem_irrefl_d (ZF.modelsKP Z) t (h ▸ xt)
  obtain ⟨y,yy,yt,_⟩ := ctx.access.outside (by decide) ty ty ty xt eq eq
  exact ⟨y,yy,yt⟩

end VisibleLayer

end InfinitaryCombinatorics.Jensen.Morass
