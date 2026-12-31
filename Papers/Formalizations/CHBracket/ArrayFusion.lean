import Formalizations.CHBracket.ArrayUnchanged
import Formalizations.CHBracket.TailSequences

/-!
# Fusing the descending sequence of root aggregates

The selected representative is an actual extension of the starting
node and lies below every finite aggregate in the quotient order.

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

namespace SplittingTree
variable (v₀ : SplittingTree τ g₀ K T)
include v₀

theorem sequence (comb : π.Combines) :
    ∃ F, τ.Sequence g₀ F ∧ ∀ l p, Rd_entry_d l p F → Aggregate π T l p := by
  obtain ⟨F,f,r⟩ := v₀.aggregates comb
  have fn := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l π.z)) f
  refine ⟨F,⟨fn,?_,?_⟩,r⟩
  · intro n j p q nj a b
    exact τ.actual (coords π.z f b).2 (v₀.decreasing (coords π.z f a).1 (.inr nj)
      (r _ _ a) (r _ _ b))
  intro i ei ia m hm
  obtain ⟨l,hl,t⟩ := v₀.stable_aggregate comb ei ia hm
  obtain ⟨p,hp,a⟩ := f.2.1 _ hl
  refine ⟨l,p,a,?_⟩
  intro j hj lj q b
  exact τ.actual_keep (coords π.z f b).2 (v₀.decreasing hl (.inr lj) (r _ _ a) (r _ _ b))
    (t _ hj lj _ _ (r _ _ a) (r _ _ b))

theorem fuse (comb : π.Combines) (fusion : τ.Fusion g₀)
    (emp : ∀ z, ¬ S.mem z a) (start : Node_d (S := S) T a a p) :
    ∃ r, S.mem r τ.Q ∧ π.Le r p ∧
      ∀ l, S.mem l w → ∀ q, Aggregate π T l q → τ.Le r q := by
  have zf' := ZFC.models_zf_l π.z
  obtain ⟨F,f,t⟩ := v₀.sequence comb
  obtain ⟨b,_,u⟩ := f.fn.2.2 _ (v₀.point start).1
  obtain rfl := merge_unique (v₀.leaf start) (aggregate_at emp (t _ _ u))
  have budget : g₀.Budget a :=
    ⟨⟨fun _ h => (emp _ h).elim,fun _ _ _ _ ⟨_,_,h⟩ => (emp _ h).elim⟩,
      ZF.finite_empty_l _ zf' v₀.omega emp⟩
  have back : g₀.BackOf τ.α a := fun _ _ _ _ ⟨_,_,h⟩ => (emp _ h).elim
  obtain ⟨r,hr,c,l⟩ := fusion _ f _ _ u _ budget back
    (fun _ _ _ _ ⟨_,_,h⟩ => (emp _ h).elim)
  refine ⟨r,hr,c.2.2.1,?_⟩
  intro j hj q g
  obtain ⟨v,_,e⟩ := f.fn.2.2 _ hj
  exact aggregate_unique (t _ _ e) g ▸ l _ _ e

end SplittingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
