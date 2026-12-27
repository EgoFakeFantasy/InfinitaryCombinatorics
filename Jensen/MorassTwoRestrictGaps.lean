import MorassTwoWideRow

/-! # Restricting an interpolated map to the original row

The inclusion from the original source into the larger row is an
actual morass arrow. Composition gives the required map on the
original source and preserves its gap pattern exactly.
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

set_predicate SameGaps_d / morassTwoSameGaps_m (m t) in M :=
  ⟪∀ x, ArrowGap_d(m,x) ↔ ArrowGap_d(t,x)⟫

theoremₛ prefix_gap (oa : M.IsOrdinal u) (uv : M.MemberSubset u v) (xu : M.mem x u)
    (sm : Arrow_d u w m) (lg : Arrow_d v w f)
    (eq : ∀ a y, M.mem a u → Rd_entry_d a y f → Rd_entry_d a y m) :
    ArrowGap_d m x ↔ ArrowGap_d f x := by
  constructor
  · rintro ⟨y,xy,b,by',p⟩
    obtain ⟨_,e⟩ := lg.get (uv _ xu)
    obtain rfl := sm.eq xy (eq _ _ xu e)
    exact ⟨_,e,b,by',fun _ l _ r => p _ l _ (eq _ _ (oa.transitive _ xu _ l) r)⟩
  rintro ⟨y,xy,b,by',p⟩
  refine ⟨y,eq _ _ xu xy,b,by',?_⟩
  intro a ax c ac
  obtain ⟨_,r⟩ := lg.get (uv _ (oa.transitive _ xu _ ax))
  obtain rfl := sm.eq ac (eq _ _ (oa.transitive _ xu _ ax) r)
  exact p _ ax _ r

namespace Stretch
variable (ctx : Stretch Z D N j b u α v w t f r)
include ctx

theoremₛ restrict (ij : M.mem i j) (ci : Cell_d D i u A) (same : SameGaps_d f t) :
    ∃ m g, Map_d D i b m ∧ SameGaps_d m t ∧ Arrow_d α w g ∧ Product_d t g m := by
  have jn := ctx.down ctx.bn ctx.leg.1
  obtain ⟨_,inc,fix⟩ := ctx.toStage.fixed_map (Initial.inclusions ctx.toStage) jn ij ci
  obtain ⟨m,mm,k⟩ := ctx.compose ctx.bn inc ctx.leg
  obtain ⟨_,cb⟩ := ctx.dst
  have ma := ctx.arrow ctx.bn ci cb mm
  have eq : ∀ a y, M.mem a u → Rd_entry_d a y f → Rd_entry_d a y m :=
    fun _ _ e r => k _ _ _ (fix _ e) r
  obtain ⟨_,h,v⟩ := ctx.interpolate
  refine ⟨m,_,mm,?_,h,?_⟩
  · intro x
    by_cases xu : M.mem x u
    · exact (prefix_gap ctx.ou ctx.uv xu ma (ctx.act ctx.leg) eq).trans (same x)
    constructor
    · rintro ⟨_,e,_⟩
      exact (xu (ma.fn.bound_l e).1).elim
    rintro ⟨_,e,_⟩
    exact (xu (ctx.data.fn.bound_l e).1).elim
  intro x y z xy yz
  have xu := (ctx.data.fn.bound_l xy).1
  obtain ⟨_,e⟩ := (ctx.act ctx.leg).get (ctx.uv _ xu)
  obtain rfl := h.eq yz (v _ _ _ xy e)
  exact eq _ _ xu e

end Stretch

end InfinitaryCombinatorics.Jensen.MorassTwo
