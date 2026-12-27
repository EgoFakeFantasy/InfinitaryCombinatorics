import Formalizations.CHBracket.SelectionShadow

/-!
# A two-color pruning of the reading tree

For a first difference in time at the distinguished coordinate,
both directed colors are already decided at the output level.
They are uniform across the whole pruned tree.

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

namespace Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}

structure GoodTree (k w α H K T D Z₀ a b : S.Domain) : Prop where
  pruning : Pruning (S := S) k w D K Z₀
  colors : ∀ {n x y l u v}, Image_d (S := S) Z₀ n x l u → Image_d (S := S) Z₀ n y l v →
    FirstBit_d (S := S) D α x y →
    Decision_d (S := S) α H K T l u v a ∧ Decision_d (S := S) α H K T l v u b

theorem at_cut (Z : S.Models ZFC) (d : AtColor_d (S := S) α H K T l u v a)
    (p : Trunc_d (S := S) l u x) (q : Trunc_d (S := S) l v y) :
    Decision_d (S := S) α H K T l x y a := by
  obtain ⟨_,_,p',q',h⟩ := d
  obtain rfl := prefix_unique Z p p'
  obtain rfl := prefix_unique Z q q'
  exact h

namespace Construction
variable {Z : S.Models ZFC} (v₀ : Construction Z w k α H K T D N H₀ n₀ s a b w R)
include v₀

theorem good (r : RichSplits Z w k α D K A B C H₀ n₀ s a b)
    (pw : S.IsPowerSetOf N A) (h : Shadows (S := S) R Z₀) :
    GoodTree (S := S) k w α H K T D Z₀ a b := by
  refine ⟨⟨v₀.levels r.co.ow h,?_⟩,?_⟩
  · intro n x y l u v p q i ik ag
    obtain ⟨_,_,_,_,e,c,j,t⟩ := (h _ _ _ _).mp p
    obtain ⟨_,_,_,_,e',c',j',t'⟩ := (h _ _ _ _).mp q
    obtain rfl := v₀.fn.2 _ _ _ e e'
    obtain ⟨_,rfl,rfl⟩ := code_unique c c'
    obtain ⟨_,hl,_,⟨_,f⟩,d⟩ := v₀.info e c
    exact ⟨agree_cut (aligned_union r.co pw r.rich f j j' ik ag) t t',
      fun o => timed_cut (r.co.ow.mem hl) ((d _ _ _ _ j j').1 _ ik ag o) t t'⟩
  intro n x y l u v p q b'
  obtain ⟨_,_,_,_,e,c,j,t⟩ := (h _ _ _ _).mp p
  obtain ⟨_,_,_,_,e',c',j',t'⟩ := (h _ _ _ _).mp q
  obtain rfl := v₀.fn.2 _ _ _ e e'
  obtain ⟨_,rfl,rfl⟩ := code_unique c c'
  obtain ⟨_,_,_,_,d⟩ := v₀.info e c
  obtain ⟨m,o⟩ := (d _ _ _ _ j j').2 b'
  exact ⟨at_cut Z m t t',at_cut Z o t' t⟩

end Construction

theorem good_tree (t : ReadingTree τ g₀ H p K T) (sq : Square (S := S) τ.Q π.R W V)
    (part : Partition_d (S := S) d W V H) (c : Arrays.Represents (S := S) w τ.α H K T C)
    (input : Input (S := S) w π.k D K)
    (r : RichSplits π.z w π.k τ.α D K A B C H₀ n₀ s a b) :
    ∃ Z₀, GoodTree (S := S) π.k w τ.α H K T D Z₀ a b := by
  have zf' := ZFC.models_zf_l π.z
  obtainₛ N,pw := ⟪𝒫(A)⟫
  obtain ⟨R,h⟩ := construct t sq part c input pw r
  obtain ⟨Z₀,g⟩ := h.encode t.omega
  exact ⟨Z₀,h.good r pw g⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
