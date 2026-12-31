import Formalizations.CHBracket.ArraySubtree
import Formalizations.CHBracket.ArrayPredensity

/-!
# Forcing the address into a pruned tree

At every specified depth of the input, the corresponding image
cylinders are predense below one common condition. The statement
also records the actual condition deciding the rectangle.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

set_predicate Inside_d / arrayInside_m (w R Q T Z p) in S :=
  ⟪p ∈ Q ∧ ∀ n ∈ w, ∀ q ∈ Q, rd_entry0_sat_l(q,p,R) →
    ∃ s ∈ Q, rd_entry0_sat_l(s,q,R) ∧ ∃ x l y r, arrayImage_sat_l(Z,n,x,l,y) ∧
      arrayNode_sat_l(T,l,y,r) ∧ rd_entry0_sat_l(s,r,R)⟫

abbrev Inside (τ : TailSystem π) (w T Z p) := Inside_d (S := S) w π.R τ.Q T Z p

namespace ReadingTree
variable (v₀ : ReadingTree τ g₀ H p K T)
include v₀

theorem root_bound (a : Node_d (S := S) T n x q) : π.Le q p := by
  obtain ⟨o,emp,ho⟩ := v₀.omega.1.1
  obtain ⟨b,e⟩ := v₀.node ho (x := o) (fun _ t => t)
  obtain rfl := v₀.base e emp
  exact v₀.lower e a (v₀.splitting.bottom (v₀.point a).1 emp)
    (fun _ => iff_of_false (emp _) (fun h => emp _ h.2))

theorem force_image (comb : π.Combines) (joins : Joins τ) (fusion : τ.Fusion g₀)
    (h : Pruning (S := S) π.k w K K Z₀) :
    ∃ r, Inside τ w T Z₀ r ∧ π.Le r p := by
  obtain ⟨A,c,b⟩ := v₀.prune h
  obtain ⟨o,emp,ho⟩ := v₀.omega.1.1
  obtain ⟨s,e⟩ := b.node ho (x := o) (fun _ l => l)
  obtain ⟨r,v,l⟩ := b.realize comb joins fusion emp e
  obtain ⟨_,_,_,u⟩ := (c _ _ _).mp e
  refine ⟨r,⟨v.1,?_⟩,π.trans (τ.has v.1) (v₀.condition u) (τ.has v₀.root) l (v₀.root_bound u)⟩
  intro n hn q hq qr
  obtain ⟨t,ht,tq,x,y,d,ty⟩ := v.2 _ hn _ hq qr
  obtain ⟨m,z,j,f⟩ := (c _ _ _).mp d
  exact ⟨_,ht,tq,x,m,z,y,j,f,ty⟩

theorem force_composite (comb : π.Combines) (joins : Joins τ) (fusion : τ.Fusion g₀)
    (f : Pruning (S := S) π.k w K D F) (g : Pruning (S := S) π.k w D K G) :
    ∃ Z r, Composition (S := S) F G Z ∧ Inside τ w T Z r ∧ π.Le r p := by
  obtain ⟨Z,h⟩ := composition π.z v₀.omega f g
  exact ⟨Z,(v₀.force_image comb joins fusion (compose v₀.ordinal f g h)).imp
    fun _ v => ⟨h,v⟩⟩

end ReadingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
