import Formalizations.CHBracket.RegisterRead
import Formalizations.CHBracket.RegisterDensity

/-!
# One small family for all seed and edge requirements

Choose one seed per test family by internal uniformization. The
register works simultaneously for every coherent address and for
every preliminary condition, with no change to the two colors.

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
open Cuts.Reading
variable {H₃ 𝒜 𝒝 𝒞 I O r₃ s₃ n₃ y₃ w₃ q₃ j₃ z₃ : S.Domain}

structure Cover (τ : TailSystem π) (g₀ : Grades π w) (X E L H p a b Z O F G : S.Domain) : Prop where
  root : S.mem p τ.Q
  basic : Basic_d (S := S) X τ.Q Z
  small : S.CardinalLessOrEqual (pairing π.z) Z X
  separate : Pool.Separated X E τ.Q π.R Z F G
  seeds : ∀ U, S.mem U L → ∃ q, S.mem q τ.Q ∧ π.Le q p ∧
    Pool.Preliminary_d (S := S) X τ.Q π.R Z O q ∧
    ∃ r, S.mem r X ∧ InOpen_d (S := S) τ.Q π.R Z r q ∧ Pool.Restriction X E τ.Q π.R Z F G r U
  request : ∀ {B V d W U}, Square (S := S) τ.Q π.R B V → Partition_d (S := S) d B V H →
    Independent.Join_d (S := S) B V H W U → S.mem a W → S.mem b W →
    ∀ {Y q A}, Register.Address τ X Z O Y → Pool.Preliminary_d (S := S) X τ.Q π.R Z O q →
    S.mem q τ.Q → g₀.Budget A → g₀.BackOf τ.α A →
      ∃ r, S.mem r Y ∧ τ.Meets g₀ q A (τ.Test X E Z F G r U)

theorem cover (v₀ : TestTree τ g₀ H p K T E D R J a b)
    (h₃ : Heights.Control τ g₀ j H₃) (comb : π.Combines) (iv : g₀.Intervals)
    (hx : S.IsHartogsNumber (pairing π.z) X w)
    (base : Last.Base (pairing π.z) w X E L)
    (seed : ∀ U, S.MemberSubset U E → ¬ Finite_d (pairing π.z) w U →
      ∃ q, Seed τ w T D R J p U q) :
    ∃ Z O F G, Cover τ g₀ X E L H p a b Z O F G := by
  let α := τ.α
  let Q := τ.Q
  let V := π.R
  let ρ := (((((((((Definable.nilEnv w).push w).push α).push Q).push V).push T).push D).push R).push J).push p
  let φ : BinarySchema 9 := {
    code := closedₛ testingSeed_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read U q : φ.denote ρ U q ↔ Seed_d (S := S) w α Q V T D R J p U q :=
    readₛ testingSeed_sat_l π.z.1 ((ρ.push U).push q) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨Y,C,f,ok⟩ := select_graph π.z φ ρ read (X := L)
    (fun _ m => seed _ (base.families _ m).1 (base.families _ m).2)
  obtain ⟨I,idx⟩ := index π.z v₀.tree.omega hx base.size
  obtain ⟨Z,O,F,G,t⟩ := tables τ w X E D R T J L I C
  have reg := t.read v₀ idx
  exact ⟨Z,O,F,G,v₀.tree.root,t.rows.1,t.small v₀ idx f,Register.separated v₀ reg,
    fun _ => t.seed v₀ idx f ok,
    fun sq part ju ha hb _ _ _ h pre hq bud back =>
      Register.request v₀ reg h₃ comb iv sq part ju ha hb h pre hq bud back⟩

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
