import SquareTransfer

/-! # The two square formulas

The same ordinal variables occur on both sides of the equivalence.
In particular the equivalence uses no choice or regularity. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Ranked_d / ranked_m (k t) in M using I :=
  ⟪∃ F, oc_card_square_sat_l(k,t,F)⟫

def comparison_m : Formula 1 0 :=
  .forallE <| .forallE <|
    .imp (Formula.isOrdinal (.bound 1)) <|
    .imp (Formula.isOrdinal .newest) <|
    .iff (square_m (.bound 1) .newest) (ranked_m (.bound 1) .newest)
derive_free_closed comparison_m

def comparison : Sentence := ⟨comparison_m,comparison_m_freeClosed⟩

theoremₛ comparison_models (Z : M.Models ZF) : M.SatisfiesSentence comparison := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  change Formula.satisfies _ comparison_m
  simp only [comparison_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_iff_iff,Formula.satisfies_isOrdinal_iff,square_sat Z,ranked_sat_l (pairs Z) Z.1]
  intro k t ko ho
  exact holds_iff_ranked Z ko ho

theoremₛ comparison_derives : Derives ZF comparison :=
  of_models .extensionality fun _ => comparison_models

theoremₛ comparison_in_L_derives : Derives ZF (inL comparison) :=
  relativize _ fun _ => comparison_models

/-- The cardinal parameter and its Hartogs number are both internal. -/
def statement_m : Formula 1 0 :=
  .forallE <| .forallE <| .forallE <|
    .imp (Formula.isOmega (.bound 2)) <|
    .imp (Formula.isInfiniteCardinal kpair_convention_l (.bound 2) (.bound 1)) <|
    .imp (hartogs_m kpair_convention_l .newest (.bound 1)) (square_m (.bound 1) .newest)
derive_free_closed statement_m

def statement : Sentence := ⟨statement_m,statement_m_freeClosed⟩

theoremₛ statement_iff (Z : M.Models ZF) :
    M.SatisfiesSentence statement ↔
      ∀ ω κ θ, M.IsOmega ω → M.IsInfiniteCardinal (pairs Z) ω κ →
        M.IsHartogsNumber (pairs Z) θ κ → Holds κ θ := by
  rw [Structure.satisfiesSentence_iff]
  have step (f : FreeVarId → M.Domain) :
      Formula.satisfies (⟨Fin.elim0,f⟩ : Env M 0) statement_m ↔
        ∀ ω κ θ, M.IsOmega ω → M.IsInfiniteCardinal (pairs Z) ω κ →
          M.IsHartogsNumber (pairs Z) θ κ → Holds κ θ := by
    simp only [statement_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_isOmega_iff,Formula.satisfies_isInfiniteCardinal_iff (pairs Z) Z.1,
      hartogs_sat_l (pairs Z) Z.1,square_sat Z]
    rfl
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

theoremₛ hartogs_successor (Z : M.Models ZF) {κ θ}
    (kc : M.IsCardinal (pairs Z) κ) (ht : M.IsHartogsNumber (pairs Z) θ κ) :
    M.IsCardinalSuccessor (pairs Z) θ κ := by
  let I := pairs Z
  obtainₛ id, ident := ⟪idₛ(κ)⟫ using I
  refine ⟨ht.isCardinal Z I,(ht.2 κ kc.1).mpr ⟨id,ident.1⟩,?_⟩
  intro a ca ka
  let K := ZF.modelsKP Z
  rcases KP.ordinal_trichotomy_l K ht.1 ca.1 with e|l|l
  · exact Or.inl e
  · exact Or.inr l
  · have bound := ca.eq_or_mem_of_cardinalLessOrEqual Z I kc ((ht.2 a ca.1).mp l)
    exact ((bound.elim (fun eq => KP.mem_irrefl_d K κ (eq ▸ ka))
      (fun ak => KP.mem_irrefl_d K κ (kc.1.transitive a ak κ ka)))).elim

end InfinitaryCombinatorics.Jensen.Square
