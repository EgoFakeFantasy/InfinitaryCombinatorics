import MorassTwoGapInterval

/-! # Where can the first ill-ordered column occur?

Look only at the last arrows of the ordinary level projection. Every
one which hits the first bad coordinate must have gap values cofinal
below or at it. A single arrow with a gap-free final interval rules it out.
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

set_predicate GapLimit_d / morassTwoGapLimit_m (f z) in M :=
  ⟪∀ w ∈ z, ∃ d y, rd_entry0_sat_l(d,y,f) ∧ ArrowGap_d(f,d) ∧ w ∈ y ∧ Le_d(y,z)⟫

set_predicate Exposed_d / morassTwoExposed_m (V H z) in M :=
  ⟪(∃ w, w ∈ z) ∧
    ∀ i f x, Map_d(V,i,H,f) → rd_entry0_sat_l(x,z,f) → GapLimit_d(f,z)⟫

set_predicate ExposedJumps_d / morassTwoExposedJumps_m (D U V H θ) in M :=
  ⟪∀ z ∈ θ, Exposed_d(V,H,z) → ∀ p, Ancestors_d(V,H,z,p) → JumpMin_d(D,U,V,H,p,z)⟫

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ exposed (ln : M.IsLimitOrdinal N) (anc : Ancestors_d V H z p)
    (bad : ¬ ColumnMin_d D U p) (minimal : ∀ e, M.mem e z → ¬ BadColumn_d D U V H e) :
    Exposed_d V H z := by
  obtain ⟨B,cut⟩ := (ctx.along anc).final_cut bad
  have c : EndpointCut Z D N U V H L z p B := ⟨cut,ln,ctx.top,ctx.hl,anc⟩
  refine ⟨ctx.bad_positive anc bad,?_⟩
  intro j f x leg xz w wz
  obtain ⟨_,_,_,ji,we,_,rec'⟩ := c.cofinal minimal leg.1 wz
  obtain ⟨d,y,t,g,ey,yz⟩ := rec'.interval ctx anc ji leg xz
  obtain ⟨_,h⟩ := ctx.last
  have yt := ctx.top.point ctx.hl h (ctx.top.bounds ctx.hl leg t).2
  exact ⟨d,y,t,g,ey.below (ctx.target.mem yt) we,yz⟩

theoremₛ exposed_iff (ln : M.IsLimitOrdinal N) :
    AllMin_d D U V H θ ↔ ExposedJumps_d D U V H θ := by
  refine ⟨fun h z zt _ => h.jumps ctx z zt,?_⟩
  intro test y yt p a
  obtainₛ X, read := ⟪z ∈ θ | BadColumn_d(D,U,V,H,z)⟫
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,m,low⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨y,(read _).mpr ⟨yt,p,a,bad⟩⟩
  obtain ⟨zt,q,b,n⟩ := (read z).mp m
  have minimal : ∀ e, M.mem e z → ¬ BadColumn_d D U V H e :=
    fun e ez h => low e ((read _).mpr ⟨ctx.target.transitive _ zt _ ez,h⟩) ez
  exact n ((ctx.jump_iff ln b minimal).mpr (test z zt (ctx.exposed ln b n minimal) q b))

end LimitProjection

end InfinitaryCombinatorics.Jensen.MorassTwo
