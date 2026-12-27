import Formalizations.CHBracket.TestingSequence

/-!
# Encoding an input word at the selected positions

Set the flags immediately before selected positions. Copy the
original digits to the positions themselves and put zero elsewhere.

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

set_predicate Raised_d / testingRaised_m (F r) in S :=
  ⟪∃ j t, rd_entry0_sat_l(j,t,F) ∧ Formula.satisfies_isSuccessor_iff(t,r)⟫

set_predicate Digit_d / testingDigit_m (F x r) in S :=
  ⟪Raised_d(F,r) ∨ ∃ j ∈ x, rd_entry0_sat_l(j,r,F)⟫

set_predicate Stamp_d / testingStamp_m (F n x l y) in S :=
  ⟪rd_entry0_sat_l(n,l,F) ∧ x ⊆ n ∧ ∀ r, r ∈ y ↔ r ∈ l ∧ Digit_d(F,x,r)⟫

theorem stamp (Z : S.Models ZFC) (e : Rd_entry_d n l F) (sx : S.MemberSubset x n) :
    ∃ y, Stamp_d (S := S) F n x l y := by
  have zf' := ZFC.models_zf_l Z
  obtainₛ y,p := ⟪r ∈ l | testingDigit_sat_l(F,x,r)⟫
  exact ⟨y,e,sx,p⟩

theorem stamp_sub (p : Stamp_d (S := S) F n x l y) : S.MemberSubset y l :=
  fun _ h => ((p.2.2 _).mp h).1

theorem digit_on (p : Stamp_d (S := S) F n x l y) (m : S.mem r l) :
    S.mem r y ↔ Digit_d (S := S) F x r := (p.2.2 _).trans (and_iff_right m)

theorem digit_same (p : Stamp_d (S := S) F n x l y) (q : Stamp_d (S := S) F m u l v)
    (h : ∀ j, Rd_entry_d j r F → (S.mem j x ↔ S.mem j u)) : S.mem r y ↔ S.mem r v := by
  refine (p.2.2 _).trans (Iff.trans (and_congr_right' (or_congr Iff.rfl ?_)) (q.2.2 _).symm)
  exact ⟨fun ⟨j,g,e⟩ => ⟨j,(h _ e).mp g,e⟩,fun ⟨j,g,e⟩ => ⟨j,(h _ e).mpr g,e⟩⟩

namespace Spaced
variable (v₀ : Spaced (S := S) w F)
include v₀

theorem stamp_digit (Z : S.Models ZFC) (ow : S.IsOrdinal w)
    (p : Stamp_d (S := S) F n x l y) (e : Rd_entry_d j r F) (rl : S.mem r l) :
    S.mem r y ↔ S.mem j x := by
  refine (digit_on p rl).trans ⟨?_,fun m => .inr ⟨j,m,e⟩⟩
  rintro (⟨_,_,u,sc⟩|⟨_,b,u⟩)
  · exact (v₀.not_adjacent Z ow e u sc).elim
  obtain rfl := v₀.inject Z ow e u
  exact b

theorem stamp_cut (Z : S.Models ZFC) (ow : S.IsOrdinal w)
    (p : Stamp_d (S := S) F n x l y) (q : Stamp_d (S := S) F m u s v)
    (nm : S.mem n m) (g : Trunc_d (S := S) n u x) :
    Trunc_d (S := S) l v y := by
  have ls := v₀.lt Z ow nm p.1 q.1
  intro r
  by_cases rl : S.mem r l
  · have rs := (ow.mem (coords Z v₀.fn q.1).2).transitive _ ls _ rl
    refine (digit_on p rl).trans (Iff.trans (or_congr Iff.rfl ?_)
      (Iff.trans (digit_on q rs).symm (and_iff_left rl).symm))
    exact ⟨fun ⟨j,h,e⟩ => ⟨j,((g _).mp h).1,e⟩,
      fun ⟨j,h,e⟩ => ⟨j,(g _).mpr ⟨h,v₀.reflect Z ow e p.1 rl⟩,e⟩⟩
  exact iff_of_false (fun h => rl (stamp_sub p _ h)) (fun h => rl h.2)

end Spaced

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
