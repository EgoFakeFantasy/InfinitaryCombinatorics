import Formalizations.CHBracket.TestingSignals
import Formalizations.CHBracket.TestingLocated

/-!
# Labels for ordinary histories

An ordinary label remembers the whole finite test history.
The extra labels for seeds have no signs and answer no depth requests.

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

set_predicate Word_d / registerWord_m (w α D R I r n x) in S :=
  ⟪n ∈ w ∧ x ⊆ n ∧ testingLegal_sat_l(α,D,R,n,x) ∧
    ∃ z, kpair0_sat_l(z,n,x) ∧ rd_entry0_sat_l(z,r,I)⟫

set_predicate Ticket_d / registerTicket_m (w α D R I u r) in S :=
  ⟪∃ n x, Word_d(w,α,D,R,I,r,n,x) ∧ (u ∈ w → u ∈ n)⟫

set_predicate Positive_d / registerPositive_m (w α D R I r c) in S :=
  ⟪∃ n x, Word_d(w,α,D,R,I,r,n,x) ∧ testingPlus_sat_l(α,D,R,n,x,c)⟫

set_predicate Negative_d / registerNegative_m (w α D R I r c) in S :=
  ⟪∃ n x, Word_d(w,α,D,R,I,r,n,x) ∧ testingMinus_sat_l(α,D,R,n,x,c)⟫

abbrev Word (τ : TailSystem π) (w D R I r n x) :=
  Word_d (S := S) w τ.α D R I r n x

structure Register (τ : TailSystem π) (w X E T D R J I Z O F G : S.Domain) : Prop where
  sub : S.MemberSubset w X
  name : ∀ n, S.mem n w → ∀ x, S.MemberSubset x n → Legal_d (S := S) τ.α D R n x →
    ∃ r, S.mem r X ∧ Word τ w D R I r n x
  unique : ∀ {r n x m y}, Word τ w D R I r n x → Word τ w D R I r m y → n = m ∧ x = y
  row : ∀ {r n x}, Word τ w D R I r n x → ∀ {q},
    Rd_entry_d r q Z ↔ Located_d (S := S) T J n x q
  answer : ∀ {u r}, S.mem u X → S.mem r X →
    (Rd_entry_d u r O ↔ Ticket_d (S := S) w τ.α D R I u r)
  yes : ∀ {r c}, S.mem r X → S.mem c E →
    (Rd_entry_d r c F ↔ Positive_d (S := S) w τ.α D R I r c)
  no : ∀ {r c}, S.mem r X → S.mem c E →
    (Rd_entry_d r c G ↔ Negative_d (S := S) w τ.α D R I r c)

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
