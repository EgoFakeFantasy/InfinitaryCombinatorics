import Formalizations.CHBracket.ArrayOrientation

/-!
# Level maps preserving the order of the coordinate splittings

The input schedule is D, the output schedule is K. A level map is
coded as a relation on pairs of a depth and a finite word. It may
skip levels, and it can depend on all earlier coordinates.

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

set_predicate Image_d / arrayImage_m (Z n x l y) in S :=
  ⟪∃ u v, kpair0_sat_l(u,n,x) ∧ kpair0_sat_l(v,l,y) ∧ rd_entry0_sat_l(u,v,Z)⟫

set_predicate Levels_d / arrayLevels_m (w Z) in S :=
  ⟪(∀ n ∈ w, ∀ x, x ⊆ n → ∃ l y, Image_d(Z,n,x,l,y)) ∧
    (∀ n x l y, Image_d(Z,n,x,l,y) → n ∈ w ∧ x ⊆ n ∧ l ∈ w ∧ y ⊆ l ∧
      (Formula.satisfies_extensionalEq_iff_eq(n,l) ∨ n ∈ l)) ∧
    (∀ n x y l m u v, Image_d(Z,n,x,l,u) → Image_d(Z,n,y,m,v) →
      Formula.satisfies_extensionalEq_iff_eq(l,m) ∧
        (Formula.satisfies_extensionalEq_iff_eq(x,y) → Formula.satisfies_extensionalEq_iff_eq(u,v))) ∧
    (∀ n x l u m y r v, Image_d(Z,n,x,l,u) → Image_d(Z,m,y,r,v) → n ∈ m →
      l ∈ r ∧ (historyTrunc_sat_l(n,y,x) → historyTrunc_sat_l(l,v,u)))⟫

set_predicate Ordered_d / arrayOrdered_m (k D K Z) in S :=
  ⟪∀ n x y l u v, arrayImage_sat_l(Z,n,x,l,u) → arrayImage_sat_l(Z,n,y,l,v) →
    ∀ i ∈ k, arrayAgree_sat_l(D,i,x,y) → arrayAgree_sat_l(K,i,u,v) ∧
      (arrayBefore_sat_l(D,i,x,y) → arrayBefore_sat_l(K,i,u,v))⟫

set_predicate Prune_d / arrayPrune_m (k w D K Z) in S :=
  ⟪Levels_d(w,Z) ∧ Ordered_d(k,D,K,Z)⟫

structure Pruning (k w D K Z : S.Domain) : Prop where
  levels : Levels_d (S := S) w Z
  ordered : Ordered_d (S := S) k D K Z

theorem prune_iff : Prune_d (S := S) k w D K Z₀ ↔ Pruning (S := S) k w D K Z₀ :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.levels,h.ordered⟩⟩

namespace Pruning
variable (h : Pruning (S := S) k w D K Z₀)
include h

theorem get (hn : S.mem n w) (sx : S.MemberSubset x n) : ∃ l y, Image_d (S := S) Z₀ n x l y :=
  h.levels.1 _ hn _ sx

theorem valid (a : Image_d (S := S) Z₀ n x l y) :
    S.mem n w ∧ S.MemberSubset x n ∧ S.mem l w ∧ S.MemberSubset y l ∧ (n = l ∨ S.mem n l) :=
  h.levels.2.1 _ _ _ _ a

theorem same (a : Image_d (S := S) Z₀ n x l u) (b : Image_d (S := S) Z₀ n y m v) :
    l = m := (h.levels.2.2.1 _ _ _ _ _ _ _ a b).1

theorem unique (a : Image_d (S := S) Z₀ n x l u) (b : Image_d (S := S) Z₀ n x m v) :
    l = m ∧ u = v :=
  ⟨h.same a b,(h.levels.2.2.1 _ _ _ _ _ _ _ a b).2 rfl⟩

theorem grows (a : Image_d (S := S) Z₀ n x l u) (b : Image_d (S := S) Z₀ m y r v)
    (nm : S.mem n m) : S.mem l r ∧ (Trunc_d (S := S) n y x → Trunc_d (S := S) l v u) :=
  h.levels.2.2.2 _ _ _ _ _ _ _ _ a b nm

theorem aligned (a : Image_d (S := S) Z₀ n x l u) (b : Image_d (S := S) Z₀ n y l v)
    (ik : S.mem i k) (d : Agree_d (S := S) D i x y) : Agree_d (S := S) K i u v :=
  (h.ordered _ _ _ _ _ _ a b _ ik d).1

theorem before (a : Image_d (S := S) Z₀ n x l u) (b : Image_d (S := S) Z₀ n y l v)
    (ik : S.mem i k) (d : Agree_d (S := S) D i x y) (o : Before_d (S := S) D i x y) :
    Before_d (S := S) K i u v := (h.ordered _ _ _ _ _ _ a b _ ik d).2 o

end Pruning
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
