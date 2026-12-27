import MorassTwoPossiblePath
import YesMetaZFC.SetTheory.InnerModel.GCH.Model

/-! # Concentrating more than κ⁺ individually realizable paths

The only use of cardinal arithmetic in concentration is the bound
on the power set of κ. Regularity is used at the second successor.
The projection, both proper diagrams, and the final row maps may
vary with the path in the hypothesis.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate SmallPower_d / morassTwoSmallPower_m (κ θ) in M using I :=
  ⟪∃ P, Formula.satisfies_isPowerSet_iff(P,κ) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(P,θ)⟫

set_predicate Concentrates_d / morassTwoConcentrates_m (κ θ) in M using I :=
  ⟪∀ Q, (∀ p ∈ Q, PossiblePath_d(κ,θ,p)) → ¬ Formula.satisfies_cardinalLessOrEqual_iff(Q,θ) →
    ∃ B, (∀ p ∈ B, p ∈ Q) ∧ Simultaneous_d(κ,θ,B)⟫

set_predicate ConcentrationLaw_d / morassTwoConcentrationLaw_m () in M using I :=
  ⟪∀ ω κ θ μ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) →
    SmallPower_d(κ,θ) → Concentrates_d(κ,θ)⟫

set_predicate Concentration_d / morassTwoConcentration_m () in M using I :=
  ⟪∀ ω κ θ μ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) →
    Concentrates_d(κ,θ)⟫

end

def concentrationLaw : Sentence :=
  ⟨morassTwoConcentrationLaw_m,morassTwoConcentrationLaw_m_freeClosed⟩

def concentration : Sentence :=
  ⟨morassTwoConcentration_m,morassTwoConcentration_m_freeClosed⟩

theoremₛ concentrate (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) (small : SmallPower_d (pairs Z) κ θ) :
    Concentrates_d (pairs Z) κ θ := by
  intro Q each large
  obtain ⟨P,ps,bound⟩ := small
  obtain ⟨J,r,s,t,idx⟩ := tags base
  let ρ : Env M 6 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1) |>.push θ |>.push J
    |>.push r |>.push s |>.push t
  let φ : BinarySchema 6 := {code :=
    closedₛ morassTwoPathAtCode_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read C p : φ.denote ρ C p ↔ PathAtCode_d (pairs Z) κ θ J r s t C p :=
    readₛ morassTwoPathAtCode_sat_l (pairs Z) Z.1 ..
  obtain ⟨C,_,B,big,fibre⟩ := large_fibre (base.next ht).2 hu bound large φ ρ read
    (fun p m => (each _ m).code ps J r s t)
  exact ⟨B,fun _ m => (fibre _ m).1,idx.realize base (fun _ m => (fibre _ m).2) big⟩

theoremₛ small_power_of_constructible (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) (vl : M.SatisfiesSentence Axioms.vl_axiom) :
    SmallPower_d (pairs Z) κ θ := by
  obtainₛ P, ps := ⟪𝒫(κ)⟫
  have inf : M.IsInfiniteCardinal (pairs Z) ω κ :=
    ⟨base.reg.isCardinal,ZF.exists_inclusionInjection Z (pairs Z) (base.ord.transitive _ base.wk)⟩
  exact ⟨P,ps,js_power_bound_l Z vl base.hw inf ps ht⟩

theoremₛ concentrationLaw_models (h : M.Models ZFC) : M.SatisfiesSentence concentrationLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoConcentrationLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ μ hw wk reg ht hu
  exact concentrate (Z := Z) (ω := ω) ⟨h,hw,wk,reg⟩ ht hu

theoremₛ concentration_models (h : M.Models ZFL) : M.SatisfiesSentence concentration := by
  let Z := lZF h
  have vl := h.2 _ .constructible
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoConcentration_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ μ hw wk reg ht hu
  have base : Base Z ω κ := ⟨js_zfc_l Z vl,hw,wk,reg⟩
  exact concentrate base ht hu (small_power_of_constructible base ht vl)

theoremₛ concentrationLaw_derives : Derives ZFC concentrationLaw :=
  of_models (.zf .extensionality) fun _ => concentrationLaw_models

theoremₛ concentration_derives : Derives ZFL concentration :=
  of_models (.zf .extensionality) fun _ => concentration_models

theoremₛ concentration_in_L_derives : Derives ZF (inL concentration) :=
  in_L _ fun _ => concentration_models

end InfinitaryCombinatorics.Jensen.MorassTwo
