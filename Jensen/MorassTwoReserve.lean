import MorassTwoAlternateLaw

/-! # Reserving a full copy of a row for an interval

The abstract embedding t and the actual map f have matching gaps
on the original domain u. For an omitted target z take the first
image above z. The alternative there agrees at all lower anchors.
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

set_predicate Reserve_d / morassTwoReserve_m (t f z g) in M :=
  ⟪(∀ x y, rd_entry0_sat_l(x,y,t) → y ∈ z →
      ∀ b, rd_entry0_sat_l(x,b,f) → rd_entry0_sat_l(x,b,g)) ∧
    ∀ x y, rd_entry0_sat_l(x,y,t) → z ∈ y →
      ∀ b a c, rd_entry0_sat_l(x,b,f) → rd_entry0_sat_l(a,c,g) → c ∈ b⟫

set_predicate Omitted_d / morassTwoOmitted_m (t z) in M :=
  ⟪∀ x, ¬ rd_entry0_sat_l(x,z,t)⟫

set_predicate TailSpace_d / morassTwoTailSpace_m (u α v r) in M :=
  ⟪Arrow_d(α,v,r) ∧ ∀ x y, rd_entry0_sat_l(x,y,r) → Le_d(u,y)⟫

structure Stretch (Z : M.Models ZF) (D N j b u α v w t f r : M.Domain) : Prop
    extends Stage Z D N where
  bn : M.mem b N
  src : ∃ A, Cell_d D j v A
  dst : ∃ B, Cell_d D b w B
  leg : Map_d D j b f
  ou : M.IsOrdinal u
  oa : M.IsOrdinal α
  uv : M.MemberSubset u v
  data : Arrow_d u α t
  tail : TailSpace_d u α v r
  gaps : ∀ x, ArrowGap_d t x → ArrowGap_d f x

namespace Stretch
variable (ctx : Stretch Z D N j b u α v w t f r)
include ctx

theoremₛ reserve (za : M.mem z α) (missing : Omitted_d t z) :
    ∃ g, Map_d D j b g ∧ Reserve_d t f z g := by
  obtainₛ A, above := ⟪x ∈ u | ∃ y, rd_entry0_sat_l(x,y,t) ∧ z ∈ y⟫
  by_cases some : ∃ x, M.mem x A
  · obtain ⟨q,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) some
    obtain ⟨qu,y,qy,zy⟩ := (above _).mp m
    have jump : ArrowGap_d t q := by
      refine ⟨y,qy,z,zy,?_⟩
      intro k kq p kp
      rcases ctx.oa.compare_eq_l Z.1 (ctx.data.fn.bound_l kp).2 za with rfl|l|l
      · exact (missing _ kp).elim
      · exact l
      exact (min _ ((above _).mpr ⟨(ctx.data.fn.bound_l kp).1,_,kp,l⟩) kq).elim
    obtain ⟨_,g,w',qw,h,d⟩ := (alternate_iff ctx.toStage ctx.bn ctx.leg).mp (ctx.gaps _ jump)
    refine ⟨_,g,?_,?_⟩
    · intro k p kp pz
      exact h k ((ctx.data.strict kp qy).mpr ((ctx.oa.mem (ctx.data.fn.bound_l qy).2).transitive
        _ zy _ pz))
    intro k p kp zp t' a c kt ac
    rcases ctx.ou.compare_eq_l Z.1 qu (ctx.data.fn.bound_l kp).1 with rfl|qk|kq
    · exact ctx.value ctx.bn ctx.leg qw kt ▸ d _ _ ac
    · have wt := (ctx.strict ctx.bn ctx.leg qw kt).mp qk
      obtain ⟨_,e⟩ := ctx.dst
      exact ((ctx.row ctx.bn e).1.mem (ctx.point ctx.bn e (ctx.bounds ctx.bn ctx.leg kt).2)).transitive
        _ wt _ (d _ _ ac)
    exact (min _ ((above _).mpr ⟨(ctx.data.fn.bound_l kp).1,_,kp,zp⟩) kq).elim
  exact ⟨f,ctx.leg,fun _ _ _ _ _ e => e,fun _ _ h l =>
    (some ⟨_,(above _).mpr ⟨(ctx.data.fn.bound_l h).1,_,h,l⟩⟩).elim⟩

end Stretch

end InfinitaryCombinatorics.Jensen.MorassTwo
