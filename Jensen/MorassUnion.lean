import MorassInclusions

/-! # The union of the earlier widths at an intermediate limit

Regularity is used only to bound a union indexed below κ. The
registry collects the graphs already occurring in earlier rows.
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

set_predicate OldMap_d / oldMap_m (D h i f) in M :=
  ⟪∃ j ∈ h, Map_d(D,i,j,f)⟫

structure UnionRow (Z : M.Models ZF) (D h w : M.Domain) : Prop extends Limit Z D h where
  inc : Inclusions_d D h
  wo : M.IsOrdinal w
  read : ∀ x, M.mem x w ↔ ∃ i, M.mem i h ∧ Pt_d D i x

theoremₛ Limit.union_width (ctx : Limit Z D h) (base : Base Z ω κ)
    (hk : M.mem h κ) (width : NarrowLevels_d D h κ) (inc : Inclusions_d D h) :
    ∃ w, M.mem w κ ∧ UnionRow Z D h w := by
  obtainₛ w, cut := ⟪x ∈ κ | ∃ i ∈ h, Pt_d(D,i,x)⟫
  have read x : M.mem x w ↔ ∃ i, M.mem i h ∧ Pt_d D i x := by
    refine (cut x).trans ⟨And.right,fun a => ⟨?_,a⟩⟩
    obtain ⟨i,ih,u,B,c,xu⟩ := a
    exact base.ord.transitive _ (width _ ih _ _ c) _ xu
  have tr : M.TransitiveSet w := by
    intro x xw y yx
    obtain ⟨i,ih,u,B,c,xu⟩ := (read x).mp xw
    exact (read y).mpr ⟨i,ih,u,B,c,(ctx.row ih c).1.transitive _ xu _ yx⟩
  have wo := KP.ordinal_of_transitive_l (ZF.modelsKP Z) tr
    (fun x m => base.ord.mem ((cut x).mp m).1)
  refine ⟨w,?_,ctx,inc,wo,read⟩
  let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  let φ : BinarySchema 1 := {code := closedₛ pt_m (.bound 2) (.bound 1) .newest}
  have read' i x : φ.denote ρ i x ↔ Pt_d D i x :=
    readₛ pt_sat_l Z.1 ..
  apply Few_d.below _ base.reg.isCardinal wo
  apply base.cover φ ρ (few_mem Z hk)
  · intro i ih X e
    obtain ⟨u,B,c⟩ := ctx.cell ih
    exact (few_mem Z (width _ ih _ _ c)).sub fun x m =>
      ctx.point ih c ((read' i x).mp ((e x).mp m).2)
  intro x xw
  obtain ⟨i,ih,p⟩ := (read x).mp xw
  exact ⟨i,ih,(read' _ _).mpr p⟩

namespace UnionRow
variable (ctx : UnionRow Z D h w)
include ctx

theoremₛ sub (ih : M.mem i h) (c : Cell_d D i u B) : M.MemberSubset u w :=
  fun x xu => (ctx.read x).mpr ⟨i,ih,u,B,c,xu⟩

theoremₛ registry : ∃ A, ∀ i f, Rd_entry_d i f A ↔ OldMap_d D h i f := by
  let I := pairs Z
  obtainₛ C, cart := ⟪w × w⟫ using I
  obtainₛ T, pow := ⟪𝒫(C)⟫
  obtainₛ U, add := ⟪h ∪ T⟫
  obtainₛ A, _rel, read := ⟪i, f ∈ U | OldMap_d(D,h,i,f)⟫ using I
  refine ⟨A,fun i f => (read i f).trans ⟨fun a => a.2.2,fun m => ?_⟩⟩
  obtain ⟨j,jh,b⟩ := m
  have ih := ctx.down jh b.1
  refine ⟨(add i).mpr (.inl ih),(add f).mpr (.inr ((pow f).mpr ?_)),j,jh,b⟩
  obtain ⟨_,_,c⟩ := ctx.cell ih
  obtain ⟨_,_,d⟩ := ctx.cell jh
  intro t tf
  obtain ⟨x,xu,y,yv,e⟩ := (ctx.arrow jh c d b).fn.1 _ tf
  exact (cart _).mpr ⟨x,ctx.sub ih c _ xu,y,ctx.sub jh d _ yv,e⟩

end UnionRow

end InfinitaryCombinatorics.Jensen.Morass
