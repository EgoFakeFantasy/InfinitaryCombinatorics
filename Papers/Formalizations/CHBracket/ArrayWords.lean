import Formalizations.CHBracket.ArrayClocks

/-!
# Counting finite binary histories inside the model

The length is stored separately. The same set of one bits can occur
at every sufficiently late time.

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

set_predicate Word_d / arrayWord_m (w x) in S :=
  ⟪∃ n ∈ w, x ⊆ n⟫

set_predicate Words_d / arrayWords_m (w X) in S :=
  ⟪∀ x, x ∈ X ↔ Word_d(w,x)⟫

set_predicate AtLength_d / arrayAtLength_m (w i x) in S :=
  ⟪i ∈ w ∧ x ⊆ i⟫

include Z

theoremₛ words (hw : S.IsOmega w) :
    ∃ X, Words_d (S := S) w X ∧ S.CardinalLessOrEqual pairs X w := by
  obtainₛ U,b := ⟪𝒫(w)⟫
  obtainₛ X,c := ⟪x ∈ U | arrayWord_sat_l(w,x)⟫
  have a : Words_d (S := S) w X := by
    refine fun x => (c _).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,iw,u⟩ := h
    exact (b _).mpr fun _ e => (hw.isOrdinal kp).transitive _ iw _ (u _ e)
  let ρ := (Definable.nilEnv w).push w
  let φ : BinarySchema 1 := {
    code := closedₛ arrayAtLength_m (.bound 2) (.bound 1) .newest }
  have read i x : φ.denote ρ i x ↔ AtLength_d (S := S) w i x :=
    readₛ arrayAtLength_sat_l ((ρ.push i).push x) (.bound 2) (.bound 1) .newest
  refine ⟨X,a,ZFC.countable_cover_l pairs Z hw φ ρ (J := w)
    (ZF.exists_inclusionInjection zf pairs (fun _ l => l)) ?_ ?_⟩
  · intro i iw D m
    obtainₛ Y,t := ⟪𝒫(i)⟫
    have f := ZF.finite_power_l zf pairs hw
      ⟨i,iw,ZF.exists_inclusionInjection zf _ (fun _ l => l)⟩ t
    exact ZF.finite_countable_l pairs zf hw (ZF.finite_subset_l pairs zf f
      fun _ e => (t _).mpr ((read _ _).mp ((m _).mp e).2).2)
  intro x mx
  obtain ⟨i,iw,h⟩ := (a _).mp mx
  exact ⟨i,iw,(read _ _).mpr ⟨iw,h⟩⟩

theoremₛ word_clock (hw : S.IsOmega w) :
    ∃ X G, Words_d (S := S) w X ∧ Recurs_d (S := S) w X G := by
  obtain ⟨X,c,b⟩ := words Z hw
  obtain ⟨n,_,hn⟩ := hw.1.1
  obtain ⟨G,h⟩ := clock Z hw b ⟨n,(c _).mpr ⟨n,hn,fun _ l => l⟩⟩
  exact ⟨X,G,c,h⟩

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
