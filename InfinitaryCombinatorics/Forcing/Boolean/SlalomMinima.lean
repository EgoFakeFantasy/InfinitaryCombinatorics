import InfinitaryCombinatorics.Forcing.Boolean.SlalomRelations

/-! Exact relational minima at the checked width function. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate BelowLocBound_d / belowLocBound_m (w h μ) in M using I :=
  ⟪∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,μ) →
    (∀ y ∈ A, Formula.satisfies_isFunctionFromTo_iff(y,w,w)) →
    ∃ x, slalom_sat_l(w,h,x) ∧ ∀ y ∈ A, ¬ ¬ caught_sat_l(w,y,x)⟫

set_predicate LocBound_d / locBound_m (w h κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,κ) ∧
      (∀ y ∈ A, Formula.satisfies_isFunctionFromTo_iff(y,w,w)) ∧
      ∀ x, slalom_sat_l(w,h,x) → ∃ y ∈ A, ¬ caught_sat_l(w,y,x)) ∧
    ∀ μ ∈ κ, belowLocBound_sat_l(w,h,μ)⟫

set_predicate BelowLocDom_d / belowLocDom_m (w h μ) in M using I :=
  ⟪∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,μ) →
    (∀ y ∈ A, slalom_sat_l(w,h,y)) →
    ∃ x, Formula.satisfies_isFunctionFromTo_iff(x,w,w) ∧ ∀ y ∈ A, ¬ caught_sat_l(w,x,y)⟫

set_predicate LocDom_d / locDom_m (w h κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,κ) ∧
      (∀ y ∈ A, slalom_sat_l(w,h,y)) ∧
      ∀ x, Formula.satisfies_isFunctionFromTo_iff(x,w,w) → ∃ y ∈ A, caught_sat_l(w,x,y)) ∧
    ∀ μ ∈ κ, belowLocDom_sat_l(w,h,μ)⟫

set_predicate BelowAntiBound_d / belowAntiBound_m (w h μ) in M using I :=
  ⟪∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,μ) →
    (∀ y ∈ A, slalom_sat_l(w,h,y)) →
    ∃ x, Formula.satisfies_isFunctionFromTo_iff(x,w,w) ∧ ∀ y ∈ A, ¬ ¬ different_sat_l(w,y,x)⟫

set_predicate AntiBound_d / antiBound_m (w h κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,κ) ∧
      (∀ y ∈ A, slalom_sat_l(w,h,y)) ∧
      ∀ x, Formula.satisfies_isFunctionFromTo_iff(x,w,w) → ∃ y ∈ A, ¬ different_sat_l(w,y,x)) ∧
    ∀ μ ∈ κ, belowAntiBound_sat_l(w,h,μ)⟫

set_predicate BelowAntiDom_d / belowAntiDom_m (w h μ) in M using I :=
  ⟪∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,μ) →
    (∀ y ∈ A, Formula.satisfies_isFunctionFromTo_iff(y,w,w)) →
    ∃ x, slalom_sat_l(w,h,x) ∧ ∀ y ∈ A, ¬ different_sat_l(w,x,y)⟫

set_predicate AntiDom_d / antiDom_m (w h κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,κ) ∧
      (∀ y ∈ A, Formula.satisfies_isFunctionFromTo_iff(y,w,w)) ∧
      ∀ x, slalom_sat_l(w,h,x) → ∃ y ∈ A, different_sat_l(w,x,y)) ∧
    ∀ μ ∈ κ, belowAntiDom_sat_l(w,h,μ)⟫

end

theorem Point.caught_at (U : Point B) {κ μ : Cardinal} {h : ℕ → ℕ} (v : TailPair B (caught h) κ μ) :
    LocBound_d U.pairs (U.proj naturals) (U.proj (width h)) (U.proj (ordName κ.ord)) ∧
    LocDom_d U.pairs (U.proj naturals) (U.proj (width h)) (U.proj (ordName μ.ord)) := by
  constructor
  · apply (caughtCode h).bounding U v.1 (p := fun a =>
      value ((args (width h) a).push naturals) (belowLocBound_m (.bound 0) (.bound 1) (.bound 2)))
    intro a V
    rw [← V.truth,belowLocBound_sat_l V.pairs V.extensional]
    rfl
  · apply (caughtCode h).minimum U v.2 (p := fun a =>
      value ((args (width h) a).push naturals) (belowLocDom_m (.bound 0) (.bound 1) (.bound 2)))
    intro a V
    rw [← V.truth,belowLocDom_sat_l V.pairs V.extensional]
    rfl

theorem Point.avoided_at (U : Point B) {κ μ : Cardinal} {h : ℕ → ℕ} (v : TailPair B (avoided h) κ μ) :
    AntiBound_d U.pairs (U.proj naturals) (U.proj (width h)) (U.proj (ordName κ.ord)) ∧
    AntiDom_d U.pairs (U.proj naturals) (U.proj (width h)) (U.proj (ordName μ.ord)) := by
  constructor
  · apply (avoidedCode h).bounding U v.1 (p := fun a =>
      value ((args (width h) a).push naturals) (belowAntiBound_m (.bound 0) (.bound 1) (.bound 2)))
    intro a V
    rw [← V.truth,belowAntiBound_sat_l V.pairs V.extensional]
    rfl
  · apply (avoidedCode h).minimum U v.2 (p := fun a =>
      value ((args (width h) a).push naturals) (belowAntiDom_m (.bound 0) (.bound 1) (.bound 2)))
    intro a V
    rw [← V.truth,belowAntiDom_sat_l V.pairs V.extensional]
    rfl

end InfinitaryCombinatorics.Forcing.Boolean
