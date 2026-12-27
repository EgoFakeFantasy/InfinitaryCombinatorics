import MorassTwoSliceEndpoint
import MorassTwoFinalRungs

/-! # Restricting an ordinal embedding at a common rank

Give the source the ranks of its images. At every cut the restriction
is an embedding between the two order types. We use the actual collapse
maps and keep both directions of the graph characterization.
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

set_predicate RestrictedEntry_d / morassTwoRestrictedEntry_m (f g m u v) in M :=
  ⟪∃ x y, rd_entry0_sat_l(x,u,f) ∧ rd_entry0_sat_l(x,y,m) ∧ rd_entry0_sat_l(y,v,g)⟫

set_predicate SliceRestriction_d / morassTwoSliceRestriction_m (a b f g m t) in M :=
  ⟪Arrow_d(a,b,t) ∧ ∀ u v, rd_entry0_sat_l(u,v,t) ↔ RestrictedEntry_d(f,g,m,u,v)⟫

theoremₛ RankSlice_d.pull_rank (p : RankSlice_d δ r i X a f)
    (q : RankSlice_d γ s i Y b g) (am : Arrow_d δ γ m)
    (u : Fn0_d δ κ r) (v : Fn0_d γ κ s) (mul : Product_d m s r)
    (xy : Rd_entry_d x y m) : M.mem x X ↔ M.mem y Y := by
  constructor
  · intro h
    obtain ⟨_,z,zi,xz⟩ := (p.1 _).mp h
    obtain ⟨_,_,yz⟩ := v.2.1 _ (am.fn.bound_l xy).2
    obtain rfl := Transitions.value_unique u (mul _ _ _ xy yz) xz
    exact (q.1 _).mpr ⟨(am.fn.bound_l xy).2,_,zi,yz⟩
  intro h
  obtain ⟨_,z,zi,yz⟩ := (q.1 _).mp h
  exact (p.1 _).mpr ⟨(am.fn.bound_l xy).1,z,zi,mul _ _ _ xy yz⟩

namespace SliceRestriction_d

theoremₛ make (Z : M.Models ZF) (p : RankSlice_d δ r i X a f)
    (q : RankSlice_d γ s i Y b g) (am : Arrow_d δ γ m)
    (u : Fn0_d δ κ r) (v : Fn0_d γ κ s) (mul : Product_d m s r) :
    ∃ t, SliceRestriction_d a b f g m t := by
  let I := pairs Z
  obtainₛ t, fn, read := ⟪c ∈ a ↦ d ∈ b | RestrictedEntry_d(f,g,m,c,d)⟫ using I
  case total =>
    intro c ca
    obtain ⟨x,xc⟩ := p.2.2.onto _ ca
    have xx := (p.2.2.function.bound_l xc).1
    obtain ⟨y,xy⟩ := am.get ((p.1 _).mp xx).1
    obtain ⟨d,_,yd⟩ := q.2.2.function.2.1 _ ((p.pull_rank q am u v mul xy).mp xx)
    exact ⟨d,x,y,xc,xy,yd⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,xc,xy,yd⟩ ⟨_,_,ec,ez,zh⟩
    obtain rfl := p.2.2.injective _ _ _ xc ec
    obtain rfl := am.eq xy ez
    exact Transitions.value_unique q.2.2.function yd zh
  case bound =>
    rintro _ _ _ ⟨_,_,_,_,yd⟩
    exact (q.2.2.function.bound_l yd).2
  have val (c d) : Rd_entry_d c d t ↔ RestrictedEntry_d f g m c d := by
    refine (read _ _).trans ⟨And.right,?_⟩
    rintro h
    obtain ⟨_,_,xc,_⟩ := id h
    exact ⟨(p.2.2.function.bound_l xc).2,h⟩
  refine ⟨t,⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,val⟩
  intro _ _ _ _ e h
  obtain ⟨_,_,xc,xy,yd⟩ := (val _ _).mp e
  obtain ⟨_,_,ue,uv,vh⟩ := (val _ _).mp h
  exact (p.2.2.member _ _ _ _ xc ue).symm.trans
    ((am.strict xy uv).trans (q.2.2.member _ _ _ _ yd vh))

theoremₛ unique (e : SliceRestriction_d a b f g m t) (Z : M.Models ZF)
    (d : SliceRestriction_d a b f g m n) : t = n := by
  apply e.1.ext Z d.1
  intro _ _ _ x y
  exact d.1.eq ((d.2 _ _).mpr ((e.2 _ _).mp x)) y

end SliceRestriction_d

end InfinitaryCombinatorics.Jensen.MorassTwo
