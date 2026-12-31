import Formalizations.CHBracket.HeightLevels
import Formalizations.CHBracket.TestingSeeds

/-!
# Deep images of test histories and agreement of signs

Use the height estimate at the level selected by the pruning.
Compatible histories agree on the shorter initial segment.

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

namespace Testing
open Arrays.Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}
variable {𝒰 𝒱 ℓ ϕ χ ι Δ₀ Ω₀ Ω₁ ι' θ' N₀ Q₂ N₁ Z₂ k₁ d₁ e₁ f₁ g₁ k' w' i₂ k₂ m₁ F₂ G₂ S₀ S₁ R₁ R₂ D₂ : S.Domain}

namespace TestTree
variable (v₀ : TestTree τ g₀ H p K T E D R J a b)
include v₀

variable {H₃ : S.Domain}

theorem avoid_image (h₃ : Heights.Control τ g₀ j H₃) (hq : S.mem q τ.Q) :
    ∃ l, S.mem l w ∧ ∀ m, S.mem l m → ∀ x r, Located_d (S := S) T J m x r →
      ∃ s, S.mem s τ.Q ∧ π.Le s q ∧ π.Apart s r := by
  obtain ⟨l,hl,u⟩ := v₀.tree.avoid_node h₃ hq
  refine ⟨l,hl,?_⟩
  rintro m lm x r ⟨n,y,g,t⟩
  obtain ⟨_,_,hn,_,mn⟩ := v₀.good.pruning.valid g
  apply u n hn _ y r t
  rcases mn with rfl|mn
  · exact lm
  exact (v₀.tree.ordinal.mem hn).transitive _ mn _ lm

theorem extension (e : Located_d (S := S) T J n x q) (f : Located_d (S := S) T J m y r)
    (nm : n = m ∨ S.mem n m) (hs : S.mem s τ.Q) (sq : π.Le s q) (sr : π.Le s r) :
    π.Le r q ∧
      (∀ c, Plus_d (S := S) τ.α D R n x c → Plus_d (S := S) τ.α D R m y c) ∧
      (∀ c, Minus_d (S := S) τ.α D R n x c → Minus_d (S := S) τ.α D R m y c) := by
  have tr := comparable v₀.tree v₀.program.input v₀.good.pruning e f nm (τ.has hs) sq sr
  have on' := v₀.tree.ordinal.mem (v₀.point e).1
  have sub : S.MemberSubset n m := by
    rcases nm with rfl|nm
    · exact fun _ u => u
    exact (v₀.tree.ordinal.mem (v₀.point f).1).transitive.memberSubset nm
  exact ⟨descends v₀.tree v₀.good.pruning e f nm tr,
    fun _ => plus_up on' sub tr,fun _ => minus_up on' sub tr⟩

theorem compatible (e : Located_d (S := S) T J n x q) (f : Located_d (S := S) T J m y r)
    (u : Legal_d (S := S) τ.α D R n x) (v : Legal_d (S := S) τ.α D R m y)
    (hs : S.mem s τ.Q) (sq : π.Le s q) (sr : π.Le s r)
    (a₀ : Plus_d (S := S) τ.α D R n x c) (b₀ : Minus_d (S := S) τ.α D R m y c) : False := by
  rcases v₀.tree.ordinal.compare_eq_l π.z.1 (v₀.point e).1 (v₀.point f).1 with h|h|h
  · exact v.2 _ ((v₀.extension e f (.inl h) hs sq sr).2.1 _ a₀) b₀
  · exact v.2 _ ((v₀.extension e f (.inr h) hs sq sr).2.1 _ a₀) b₀
  exact u.2 _ a₀ ((v₀.extension f e (.inr h) hs sr sq).2.2 _ b₀)

end TestTree
end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
