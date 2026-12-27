import Formalizations.CHBracket.ArrayCoherence

/-!
# Simultaneous product reading on the complete binary tree

The hypotheses are the quotient, its grading, countable support,
and the finite partition of the square. At any depth the readings
cover exactly the pairs required there. Each earlier split is
remembered at every later level.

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

structure ReadingTree (τ : TailSystem π) (g₀ : Grades π w) (H p K T : S.Domain) : Prop where
  omega : S.IsOmega w
  root : S.mem p τ.Q
  schedule : Schedule τ g₀ w K
  first : Returns_d (S := S) w K τ.α
  repeats : ∀ {r i}, Rd_entry_d r i K → Returns_d (S := S) w K i
  depth : ∀ {n F}, LevelAt_d (S := S) T n F → S.mem n w
  get : ∀ {n}, S.mem n w → ∃ F, LevelAt_d (S := S) T n F
  unique : ∀ {n F G}, LevelAt_d (S := S) T n F → LevelAt_d (S := S) T n G → F = G
  sync : ∀ {n F}, LevelAt_d (S := S) T n F → ∃ X, S.IsPowerSetOf X n ∧ Sync τ X K F
  ready : ∀ {n F}, LevelAt_d (S := S) T n F → Ready_d (S := S) τ.α H K F
  base : ∀ {n x q}, Node_d (S := S) T n x q → (∀ z, ¬ S.mem z n) → q = p
  offspring : ∀ {n F m G i}, LevelAt_d (S := S) T n F → LevelAt_d (S := S) T m G →
    S.mem n m → Rd_entry_d n i K → Offspring g₀ n i F G
  changes : ∀ {n x q i}, Node_d (S := S) T n x q → g₀.Active i →
    ¬ S.mem i τ.α → π.Change q i → Returns_d (S := S) w K i

theorem reading_tree (hw : S.IsOmega w) (sq : Square (S := S) τ.Q π.R B V)
    (e : Partition_d (S := S) d B V H) (ea : g₀.Active τ.α)
    (counted : π.Counted w) (hp : S.mem p τ.Q) :
    ∃ K T, ReadingTree τ g₀ H p K T := by
  have ow := hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))
  obtain ⟨D,f⟩ := tickets π.z hw
  obtain ⟨U,b⟩ := π.book counted
  obtain ⟨T,v⟩ := build hw sq e ea b f hp
  obtain ⟨K,s,a⟩ := v.schedule hw
  refine ⟨K,T,hw,hp,s,v.root_returns hw f a,v.repeats hw f a,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro _ _ ⟨_,h⟩
    exact v.index h
  · intro n h
    obtain ⟨J,F,c⟩ := v.get h
    exact ⟨F,J,c⟩
  · rintro _ _ _ ⟨_,c⟩ ⟨_,c'⟩
    exact (v.eq c c').2
  · rintro _ _ ⟨_,c⟩
    exact v.sync a c
  · rintro _ _ ⟨_,c⟩
    exact v.ready ow a c
  · rintro _ _ _ ⟨_,⟨_,c⟩,l⟩ o
    exact v.base c o l
  · rintro _ _ _ _ _ ⟨_,c⟩ ⟨_,c'⟩
    exact v.offspring ow a c c'
  rintro _ _ _ _ ⟨_,⟨_,c⟩,l⟩
  exact v.changes hw f b a c l

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
