import Formalizations.CHBracket.FrontGrowth

/-!
# Aligning the initial segments of branch representatives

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

namespace TailSystem
variable (τ : TailSystem π)

theorem roots_above (ik : S.mem i π.k) (ai : τ.α = i ∨ S.mem τ.α i)
    (hp : π.Has p) (hq : π.Has q) (px : π.Cut i p x) (qx : π.Cut i q x)
    (pa : π.Cut τ.α p a) : π.Cut τ.α q a := by
  obtain ⟨b,xb⟩ := π.cut (.inr τ.cut) px.1.1
  obtain rfl := π.unique (π.compose (.inr ik) ai hp px xb) pa
  exact π.compose (.inr ik) ai hq qx xb

theorem same_tail (ik : S.mem i π.k) (ai : τ.α = i ∨ S.mem τ.α i)
    (hp : S.mem p τ.Q) (hq : π.Has q) (px : π.Cut i p x) (qx : π.Cut i q x) :
    S.mem q τ.Q := by
  obtain ⟨a,m,pa⟩ := τ.root hp
  exact (τ.live _).mpr ⟨hq,a,m,τ.roots_above ik ai (τ.has hp) hq px qx pa⟩

theorem fork_root (ei : g₀.Active i) (ai : τ.α = i ∨ S.mem τ.α i)
    (f : g₀.Fork i p q r) (pa : π.Cut τ.α p a) : π.Cut τ.α q a ∧ π.Cut τ.α r a := by
  obtain ⟨hq,hr,_,_,u,v,t⟩ := g₀.fork_spec ei f
  exact ⟨τ.roots_above (g₀.below ei) ai f.1 hq u v pa,
    τ.roots_above (g₀.below ei) ai f.1 hr u t pa⟩

theorem fork_live (ei : g₀.Active i) (ai : τ.α = i ∨ S.mem τ.α i)
    (f : g₀.Fork i p q r) (hp : S.mem p τ.Q) : S.mem q τ.Q ∧ S.mem r τ.Q := by
  obtain ⟨a,m,pa⟩ := τ.root hp
  obtain ⟨hq,hr,_⟩ := g₀.fork_spec ei f
  obtain ⟨v,u⟩ := τ.fork_root ei ai f pa
  exact ⟨(τ.live _).mpr ⟨hq,_,m,v⟩,(τ.live _).mpr ⟨hr,_,m,u⟩⟩

theorem align (peel : g₀.Peel C D i m n) (b : g₀.BackOf τ.α C)
    (hp : π.Has p) (pa : π.Cut i p a) (hq : S.mem q τ.Q) (qx : π.Cut i q x) (xa : π.Le x a) :
    ∃ s, S.mem s τ.Q ∧ π.Cut i s x ∧ g₀.Save D p s ∧ π.Rebase i p s := by
  have ik := g₀.below peel.1
  have ai := g₀.first_le (g₀.peel_first peel) τ.cut b
  obtain ⟨s,t,d⟩ := π.rebase_to (.inr ik) hp pa qx.1 xa
  have v := g₀.rebase_save (g₀.back_sub (g₀.first_back (g₀.peel_first peel))
    peel.2.2.2.2.1.sub) t
  exact ⟨s,τ.same_tail ik ai hq v.2.1 qx d,d,v,t⟩

theorem fork_parent (ei : g₀.Active i) (ai : τ.α = i ∨ S.mem τ.α i)
    (f : g₀.Fork i p q r) (hq : S.mem q τ.Q) : S.mem p τ.Q := by
  obtain ⟨_,_,_,_,u,v,_⟩ := g₀.fork_spec ei f
  exact τ.same_tail (g₀.below ei) ai hq f.1 v u

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
