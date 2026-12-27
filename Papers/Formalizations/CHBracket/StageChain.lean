import Formalizations.CHBracket.StageActual

/-!
# Interpreted descending sequences and local comparisons

A comparison modulo the root filter can be witnessed below any given
member. Restricting further preserves all grades above the cut.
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
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
namespace ReadingRows
variable {g₀ : Grades π w}
variable {G₀' : S.Domain → Prop}

def Final (g₀ : Grades π w) (α : S.Domain) (G₀' : S.Domain → Prop) (F i m n : S.Domain) :=
  ∀ j, S.mem j w → ¬ S.mem j n → ∀ l, S.mem l w → S.mem j l →
    ∀ p q, Hit π α G₀' F j p → Hit π α G₀' F l q → Preserved g₀ α G₀' i m p q

structure Chain (g₀ : Grades π w) (α : S.Domain) (G₀' : S.Domain → Prop)
    (F : S.Domain) : Prop where
  hw : S.IsOmega w
  total : ∀ n, S.mem n w → ∃ p, Hit π α G₀' F n p
  descends : ∀ j l, S.mem j w → S.mem l w → S.mem j l →
    ∀ p q, Hit π α G₀' F j p → Hit π α G₀' F l q → Below π α G₀' p q
  steady : ∀ i, g₀.Active i → ¬ S.mem i α → ∀ m, S.mem m w →
    ∃ n, S.mem n w ∧ Final g₀ α G₀' F i m n

namespace RootFilter
variable (f₀ : RootFilter π α G₀')
include f₀

theorem after_cut (ei : g₀.Active i) (ia : ¬ S.mem i α) : α = i ∨ S.mem α i := by
  rcases π.ord.compare_eq_l π.z.1 f₀.ak (g₀.below ei) with h|h|h
  · exact .inl h
  · exact .inr h
  exact (ia h).elim

theorem restrict_below (ha : G₀' a) (hp : π.Has p) (h : Below π α G₀' p q) :
    ∃ b r, G₀' b ∧ Subroot π α a b ∧ Over π α q b r ∧ π.Le r p := by
  obtain ⟨x,y,d,o,l⟩ := h
  obtain ⟨b,j,ab,xb⟩ := f₀.pair _ _ ha d
  obtain ⟨r,t,u⟩ := lower_over π f₀.ak o xb
  obtain ⟨hr,ry⟩ := π.rebase_le t.1
  exact ⟨b,r,j,ab,u,π.trans hr t.1.1 hp ry l⟩

theorem restrict_preserved (ha : G₀' a) (hp : π.Has p) (ei : g₀.Active i)
    (ia : ¬ S.mem i α) (hm : S.mem m w) (h : Preserved g₀ α G₀' i m p q) :
    ∃ b r, G₀' b ∧ Subroot π α a b ∧ Over π α q b r ∧ π.Le r p ∧ g₀.KeepsAt i m p r := by
  obtain ⟨x,y,d,o,l,k'⟩ := h
  obtain ⟨b,j,ab,xb⟩ := f₀.pair _ _ ha d
  obtain ⟨r,t,u⟩ := lower_over π f₀.ak o xb
  obtain ⟨hr,ry⟩ := π.rebase_le t.1
  exact ⟨b,r,j,ab,u,π.trans hr t.1.1 hp ry l,
    g₀.keep_trans ei hm k' (g₀.rebase_keep ei hm (f₀.after_cut ei ia) t.1)⟩

end RootFilter
end ReadingRows
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
