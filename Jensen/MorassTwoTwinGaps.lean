import MorassTwoSingleWitness

/-! # Two moves on the same level map

Move the earlier level, then move the transported later level. The two
critical points are exactly the jumps of the composite, even at limits.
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

set_predicate TwinGap_d / morassTwoTwinGap_m (f x y z w) in M :=
  ⟪x ∈ z ∧ y ∈ w ∧ Fixed_d(x,f) ∧ rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(z,w,f) ∧
    ∀ t, ArrowGap_d(f,t) ↔ Same_d(t,x) ∨ Same_d(t,z)⟫

theoremₛ SingleGap_d.gap (p₀ : SingleGap_d f x y) (a₀ : Arrow_d a b f)
    (xy : M.mem x y) : ArrowGap_d f x := by
  refine ⟨y,p₀.2.1,x,xy,?_⟩
  intro i ix j ij
  exact a₀.eq (p₀.1 _ ix) ij ▸ ix

theoremₛ SingleGap_d.double (p₀ : SingleGap_d f x y) (p₁ : SingleGap_d g r w)
    (Z : M.Models ZF) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (oc : M.IsOrdinal c)
    (af : Arrow_d a b f) (ag : Arrow_d b c g) (ah : Arrow_d a c h)
    (mul : Product_d f g h) (xz : M.mem x z) (xy : M.mem x y)
    (zr : Rd_entry_d z r f) (rw : M.mem r w) : TwinGap_d h x y z w := by
  have yr := (af.strict p₀.2.1 zr).mp xz
  have yk := p₁.1 _ yr
  refine ⟨xz,(ag.strict yk p₁.2.1).mp yr,?_,mul _ _ _ p₀.2.1 yk,
    mul _ _ _ zr p₁.2.1,?_⟩
  · intro i ix
    have or' := ob.mem (ag.fn.bound_l p₁.2.1).1
    have ir := or'.transitive _ yr _ ((or'.mem yr).transitive _ xy _ ix)
    exact mul _ _ _ (p₀.1 _ ix) (p₁.1 _ ir)
  intro t
  constructor
  · intro gap
    obtain ⟨_,e,_⟩ := id gap
    obtain ⟨_,u,_⟩ := mul.middle af.fn ag.fn ah.fn e
    rcases gap.factors Z af ag ah oc mul u with k|k
    · exact .inl (p₀.2.2 _ k)
    obtain rfl := p₁.2.2 _ k
    exact .inr (af.inj Z oa u zr)
  rintro (rfl|rfl)
  · exact (p₀.gap af xy).lift_first af ag ah ob mul
  exact (p₁.gap ag rw).lift_last af ag ah mul zr

end InfinitaryCombinatorics.Jensen.MorassTwo
