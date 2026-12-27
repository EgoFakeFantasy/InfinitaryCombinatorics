import Formalizations.CHBracket.RegisterRows

/-!
# Internal construction of the four label relations

Build each table by separation, with the label and condition
bounds in force even for pairs that do not code ordinary words.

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

structure Tables (τ : TailSystem π) (w X E D R T J L I C Z O F G : S.Domain) : Prop where
  rows : Table X τ.Q Z (Record_d (S := S) w τ.α D R T J L I C)
  tickets : Table X X O (Ticket_d (S := S) w τ.α D R I)
  yes : Table X E F (Positive_d (S := S) w τ.α D R I)
  no : Table X E G (Negative_d (S := S) w τ.α D R I)

theorem tables (τ : TailSystem π) (w X E D R T J L I C : S.Domain) :
    ∃ Z O F G, Tables τ w X E D R T J L I C Z O F G := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  let α := τ.α
  obtain ⟨P₀,u⟩ := KP.kprod_exists_l kp' X τ.Q
  obtain ⟨P₁,v⟩ := KP.kprod_exists_l kp' X X
  obtain ⟨P₂,e⟩ := KP.kprod_exists_l kp' X E
  obtainₛ Z,t := ⟪z ∈ P₀ | ∃ r q, kpair0_sat_l(z,r,q) ∧
    registerRecord_sat_l(w,α,D,R,T,J,L,I,C,r,q)⟫
  obtainₛ O,s := ⟪z ∈ P₁ | ∃ u r, kpair0_sat_l(z,u,r) ∧ registerTicket_sat_l(w,α,D,R,I,u,r)⟫
  obtainₛ F,g := ⟪z ∈ P₂ | ∃ r c, kpair0_sat_l(z,r,c) ∧ registerPositive_sat_l(w,α,D,R,I,r,c)⟫
  obtainₛ G,h := ⟪z ∈ P₂ | ∃ r c, kpair0_sat_l(z,r,c) ∧ registerNegative_sat_l(w,α,D,R,I,r,c)⟫
  exact ⟨Z,O,F,G,cut_table kp' u t,cut_table kp' v s,cut_table kp' e g,cut_table kp' e h⟩

theorem small_rows (Z : S.Models ZFC) (basic : Basic_d (S := S) X Q Z₀)
    (one : ∀ r p q, Rd_entry_d r p Z₀ → Rd_entry_d r q Z₀ → p = q) :
    S.CardinalLessOrEqual (pairing Z) Z₀ X := by
  have zf' := ZFC.models_zf_l Z
  obtainₛ f,fn,m := ⟪z ∈ Z₀ ↦ r ∈ X | ∃ q, kpair0_sat_l(z,r,q)⟫ using (pairing Z)
  case total =>
    intro z hz
    obtain ⟨r,_,q,_,e⟩ := basic _ hz
    exact ⟨r,q,e⟩
  case bound =>
    rintro z r hz ⟨q,a'⟩
    obtain ⟨t,ht,_,_,b'⟩ := basic _ hz
    exact (kpair_injective_l _ b' a').1 ▸ ht
  case unique =>
    rintro z _ r t ⟨_,a'⟩ ⟨_,b'⟩
    exact (kpair_injective_l _ a' b').1
  refine ⟨f,fn,?_⟩
  intro z y r a' b'
  obtain ⟨hz,q,t⟩ := (m _ _).mp a'
  obtain ⟨hy,s,u⟩ := (m _ _).mp b'
  obtain rfl := one _ _ _ ⟨_,t,hz⟩ ⟨_,u,hy⟩
  exact kpair_unique_l _ Z.1 t u

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
