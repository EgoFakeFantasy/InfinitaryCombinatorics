import MorassTwoChangeProduct

/-! # Transport before a marked extension

If a marking is first carried by an arbitrary increasing map, the new square
is still a pullback. The ambient map can have jumps of its own.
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

set_predicate MarkPullback_d / morassTwoMarkPullback_m (t f g m) in M :=
  ⟪(∀ i x z y, rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(i,z,t) →
      rd_entry0_sat_l(x,y,m) → rd_entry0_sat_l(z,y,g)) ∧
    ∀ x z y, rd_entry0_sat_l(x,y,m) → rd_entry0_sat_l(z,y,g) →
      ∃ i, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,z,t)⟫

theoremₛ arrow_product (Z : M.Models ZF) (a : Arrow_d u v f) (b : Arrow_d v w g) :
    ∃ m, Arrow_d u w m ∧ Product_d f g m := by
  have k := ZF.modelsKP Z
  obtain ⟨m,fn,h⟩ := ZF.exists_compositionFunction Z (pairs Z)
    (fn0_function_l k a.fn) (fn0_function_l k b.fn)
  have p : Product_d f g m := fun _ _ _ e d =>
    (h _ _).mpr ⟨(a.fn.bound_l e).1,_,e,d⟩
  exact ⟨m,p.arrow a b (fn0_of_function_l k fn),p⟩

theoremₛ MarkChange_d.pull (c : MarkChange_d t p g n) (Z : M.Models ZF)
    (ou : M.IsOrdinal u) (af : Arrow_d σ u f) (ap : Arrow_d σ v p)
    (ad : Arrow_d u v d) (an' : Arrow_d v w n) (am : Arrow_d u w m)
    (fd : Product_d f d p) (dn : Product_d d n m) : MarkPullback_d t f g m := by
  constructor
  · intro i x z y ix iz xy
    obtain ⟨_,e,q⟩ := dn.middle ad.fn an'.fn am.fn xy
    exact c.1 _ _ _ _ (fd _ _ _ ix e) iz q
  intro x z y xy zy
  obtain ⟨_,e,q⟩ := dn.middle ad.fn an'.fn am.fn xy
  obtain ⟨i,r,s⟩ := c.2.1 _ _ _ q zy
  obtain ⟨_,a,b⟩ := fd.middle af.fn ad.fn ap.fn r
  exact ⟨i,ad.inj Z ou b e ▸ a,s⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
