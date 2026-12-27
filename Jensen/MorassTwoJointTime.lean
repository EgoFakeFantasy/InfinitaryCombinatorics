import MorassTwoLateGapLaw

/-! # When a canonical gap first becomes visible

Each strict cut is missed at its own level. Directedness gives
a later level at which it occurs on an arrow with its mark. From
then on every arrow reaching that mark contains the cut.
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

theoremₛ JointAt_d.read_below (both : JointAt_d F a ξ z y)
    (st : Stage Z F N) (ξn : M.mem ξ N) (zy : M.mem z y)
    (last : Leg_d F a ξ d) (xy : Rd_entry_d x y d) : ∃ u, Rd_entry_d u z d := by
  obtain ⟨_,_,_,leg,e,h⟩ := both
  have l := (st.strict ξn leg e h).mpr zy
  obtain ⟨_,same⟩ := st.agree ξn leg last h xy
  exact ⟨_,same _ l _ e⟩

theoremₛ JointCut_d.eventually (cut : JointCut_d F b ξ y z)
    (st : Stage Z F N) (ξn : M.mem ξ N) (lim : M.IsLimitOrdinal ξ)
    (pt : Pt_d F ξ y) (bξ : M.mem b ξ) :
    ∃ a, M.mem a ξ ∧ M.mem b a ∧ JointAt_d F a ξ z y := by
  obtain ⟨_,_,c,m⟩ := id pt
  obtain ⟨_,l,_,_,_,p,h,k⟩ := Ancestors_d.common st ξn lim bξ
    ⟨_,_,c,(st.row ξn c).1.transitive _ m _ cut.1⟩ pt
  exact ⟨_,p.1,l,_,_,_,p,h,k⟩

theoremₛ JointCut_d.unique (c₀ : JointCut_d F i ξ y u) (c₁ : JointCut_d F i ξ y v)
    (Z : M.Models ZF) (oy : M.IsOrdinal y) : u = v :=
  (c₀.le Z oy c₁.1 c₁.2.1).antisymm Z (oy.mem c₁.1) (c₁.le Z oy c₀.1 c₀.2.1)

set_predicate TimeRequest_d / morassTwoTimeRequest_m (F ξ q t b l a) in M :=
  ⟪∀ j y z, rd_entry0_sat_l(l,j,t) → rd_entry0_sat_l(j,y,q) →
    JointCut_d(F,b,ξ,y,z) → JointAt_d(F,a,ξ,z,y)⟫

structure Timing (Z : M.Models ZF) (κ γ F N ξ q : M.Domain) : Prop where
  st : Stage Z F N
  ξn : M.mem ξ N
  kξ : M.mem κ ξ
  mark : RowMark_d F ξ γ q
  long : LongMarks_d (pairs Z) κ F ξ q

namespace Timing
variable (ctx : Timing Z κ γ F N ξ q)
include ctx

theoremₛ point (e : Rd_entry_d i y q) : Pt_d F ξ y := by
  obtain ⟨_,_,c,h⟩ := ctx.mark
  exact ⟨_,_,c,(h.fn.bound_l e).2⟩

theoremₛ cut (e : Rd_entry_d i y q) (bξ : M.mem b ξ) :
    ∃ z, JointCut_d F b ξ y z :=
  (ctx.long.2.2.1 _ _ e).cut ctx.st ctx.ξn (ctx.point e) bξ

theoremₛ request (at₀ : Arrow_d σ γ t) (bξ : M.mem b ξ) (ls : M.mem l σ) :
    ∃ a, M.mem a ξ ∧ TimeRequest_d F ξ q t b l a := by
  obtain ⟨_,lj⟩ := at₀.get ls
  obtain ⟨_,_,c,aq⟩ := ctx.mark
  obtain ⟨_,jy⟩ := aq.get (at₀.fn.bound_l lj).2
  obtain ⟨_,u⟩ := ctx.cut jy bξ
  obtain ⟨_,a,_,both⟩ := u.eventually ctx.st ctx.ξn ctx.long.1 (ctx.point jy) bξ
  refine ⟨_,a,?_⟩
  intro _ _ _ e f' v
  obtain rfl := at₀.eq lj e
  obtain rfl := aq.eq jy f'
  obtain rfl := u.unique v Z ((ctx.st.row ctx.ξn c).1.mem (aq.fn.bound_l jy).2)
  exact both

end Timing

end InfinitaryCombinatorics.Jensen.MorassTwo
