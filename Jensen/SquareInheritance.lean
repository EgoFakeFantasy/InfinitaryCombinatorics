import SquareGraph

/-! # Transfer at a correct successor and the alternative when it drops

These are theorems of ZF about the ambient universe. The comparison
does not assume that every set is constructible. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable {ω κ θ δ S F : M.Domain}

section
variable (K : M.Models KP)

set_predicate Outcome_d / outcome_m (κ θ) in M using (kp_pair_l K), K, K.1 :=
  ⟪∃ δ, κ ∈ δ ∧ InnerNext_d(κ,δ) ∧ InnerSystem_d(κ,δ) ∧
    (Formula.satisfies_extensionalEq_iff_eq(δ,θ) ∨
      (δ ∈ θ ∧ Formula.satisfies_equinumerous_iff(δ,κ) ∧
        ∀ f, Formula.satisfies_isInjectionFromTo_iff(f,δ,κ) → ¬ l_sat_l(f)))⟫
end

theoremₛ outcome (Z : M.Models ZF) (ko : M.IsOrdinal κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) :
    Outcome_d (ZF.modelsKP Z) κ θ := by
  obtain ⟨δ,m,n,g⟩ := constructible_graph Z ko
  refine ⟨δ,m,n,g,?_⟩
  rcases InnerNext_d.compare Z n m ht with e|⟨l,b⟩
  · exact .inl e
  exact .inr ⟨l,b,InnerNext_d.no_injection Z n⟩

theoremₛ of_agreement (Z : M.Models ZF) (ko : M.IsOrdinal κ)
    (n : InnerNext_d (ZF.modelsKP Z) κ θ) :
    Holds κ θ := by
  obtain ⟨δ,_,t,S,l,F,_,u⟩ := constructible_graph Z ko
  exact (InnerNext_d.unique Z t n) ▸ (show Holds κ δ from ⟨S,l,F,u⟩)

variable (K : M.Models KP) in
set_predicate OutcomeLaw_d / outcomeLaw_m () in M using (kp_pair_l K), K, K.1 :=
  ⟪∀ κ θ, Formula.satisfies_isOrdinal_iff(κ) → hartogs_sat_l(θ,κ) → Outcome_d(κ,θ)⟫

def outcomeStatement : Sentence := ⟨outcomeLaw_m,outcomeLaw_m_freeClosed⟩

theoremₛ outcome_iff (Z : M.Models ZF) :
    M.SatisfiesSentence outcomeStatement ↔
      ∀ κ θ, M.IsOrdinal κ →
        M.IsHartogsNumber (pairs Z) θ κ → Outcome_d (ZF.modelsKP Z) κ θ := by
  rw [Structure.satisfiesSentence_iff]
  have step f := outcomeLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

theoremₛ outcome_derives : Derives ZF outcomeStatement :=
  of_models .extensionality fun _ Z => (outcome_iff Z).mpr fun _ _ => outcome Z

variable (Z : M.Models ZF) in
set_predicate Agreement_d / agreement_m () in M using (pairs Z), (ZF.modelsKP Z), Z, Z.1 :=
  ⟪∀ κ θ, Formula.satisfies_isOrdinal_iff(κ) → hartogs_sat_l(θ,κ) →
    InnerNext_d(κ,θ) → square_sat(κ,θ)⟫

def agreement : Sentence := ⟨agreement_m,agreement_m_freeClosed⟩

theoremₛ agreement_iff (Z : M.Models ZF) :
    M.SatisfiesSentence agreement ↔
      ∀ κ θ, M.IsOrdinal κ →
        M.IsHartogsNumber (pairs Z) θ κ → InnerNext_d (ZF.modelsKP Z) κ θ → Holds κ θ := by
  rw [Structure.satisfiesSentence_iff]
  have step f := agreement_sat_l Z (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

theoremₛ agreement_derives : Derives ZF agreement :=
  of_models .extensionality fun _ Z =>
    (agreement_iff Z).mpr fun _ _ ko _ => of_agreement Z ko

end InfinitaryCombinatorics.Jensen.Square
