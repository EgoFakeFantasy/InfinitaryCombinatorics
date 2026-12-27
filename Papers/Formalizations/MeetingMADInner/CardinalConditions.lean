import InfinitaryCombinatorics.PCF.ShelahGuessingCover
import InfinitaryCombinatorics.PCF.RegularGuessing

/-! # The arithmetic inputs to Proposition 9.1

The paper's exceptional limit cardinals disappear when the genuine
countable-cover formula holds.  This module does not use any extra
inner-model assumptions, and does not assert the global scheduling
construction from just the local successor table. -/

namespace Formalizations.MeetingMADInner
open Cardinal Set
open InfinitaryCombinatorics
open InfinitaryCombinatorics.PCF
open InfinitaryCombinatorics.ShelahGuessing
universe u

/-- A limit cardinal in the nontrivial range: every smaller cardinal
has its successor strictly below it. -/
def LimitCardinal (γ : Cardinal.{u}) : Prop :=
  ∀ ρ < γ, Order.succ ρ < γ

/-- Equality of the countable inclusion-cofinality with the ambient
cardinal at every uncountable cardinal of uncountable cofinality. -/
theorem countableCof_eq_of_uncountable_cof (cover : CountableCoverFormula.{u})
    {ρ : Cardinal.{u}} (hρ : ℵ₀ < ρ) (hc : ℵ₀ < ρ.ord.cof) :
    countableCof ρ = ρ := by
  rw [cover ρ hρ, ite_eq_right hc.ne']

/-- All successors of infinite cardinals are good countable-cover stages. -/
theorem countableCof_succ (cover : CountableCoverFormula.{u})
    {ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ) :
    countableCof (Order.succ ρ) = Order.succ ρ := by
  have hbig : ℵ₀ < Order.succ ρ := hρ.trans_lt (Order.lt_succ ρ)
  apply countableCof_eq_of_uncountable_cof cover hbig
  rwa [(isRegular_succ hρ).cof_ord]

/-- Good stages occur cofinally below every uncountable limit cardinal. -/
theorem good_stages_unbounded (cover : CountableCoverFormula.{u})
    {γ : Cardinal.{u}} (hγ : ℵ₀ < γ) (hlim : LimitCardinal γ) :
    ∀ δ < γ, ∃ ρ, δ < ρ ∧ ρ < γ ∧ ℵ₀ < ρ ∧ countableCof ρ = ρ := by
  intro δ hd
  let ξ := max δ ℵ₀
  have hξ : ξ < γ := max_lt hd hγ
  have h0 : ℵ₀ ≤ ξ := le_max_right _ _
  exact ⟨Order.succ ξ, (le_max_left δ ℵ₀).trans_lt (Order.lt_succ ξ),
    hlim ξ hξ, h0.trans_lt (Order.lt_succ ξ), countableCof_succ cover h0⟩

/-- The exceptional set of Proposition 9.1(iii). Its bounding condition
uses a strict bound; replacing it by a non-strict bound is equivalent
at a limit cardinal. -/
def Exceptional (μ : Cardinal.{u}) :=
  {γ : Cardinal.{u} | γ < μ ∧ LimitCardinal γ ∧ γ.ord.cof = ℵ₁ ∧
    ∃ δ < γ, ∀ ρ < γ, ℵ₀ ≤ ρ → countableCof ρ = ρ → ρ ≤ δ}

theorem exceptional_empty (cover : CountableCoverFormula.{u}) (μ : Cardinal.{u}) :
    Exceptional μ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro γ hγ
  obtain ⟨_,hlim,hcf,δ,hd,hbound⟩ := hγ
  have hc : γ.ord.cof ≤ γ := by simpa using Ordinal.cof_le_card γ.ord
  rw [hcf] at hc
  have hbig : ℵ₀ < γ := aleph0_lt_aleph_one.trans_le hc
  obtain ⟨ρ,hδ,hργ,hρ,hgood⟩ := good_stages_unbounded cover hbig hlim δ hd
  exact hδ.not_ge (hbound ρ hργ hρ.le hgood)

/-- The regressive-injection condition is solved literally by the empty domain. -/
theorem exceptional_injection (cover : CountableCoverFormula.{u}) (μ : Cardinal.{u}) :
    ∃ j : Exceptional μ → Cardinal.{u}, Function.Injective j ∧
      ∀ γ, j γ < μ ∧ j γ < γ.val := by
  have hE := exceptional_empty cover μ
  have hn : ∀ γ : Exceptional μ, False := fun γ =>
    Set.eq_empty_iff_forall_notMem.mp hE γ.val γ.property
  exact ⟨fun γ => False.elim (hn γ), fun a _ _ => False.elim (hn a),
    fun γ => False.elim (hn γ)⟩

/-- Ordinary regular predecessors above ω1 need no square premise. -/
theorem regular_local_table (cover : CountableCoverFormula.{u})
    {ρ : Cardinal.{u}} (hr : ρ.IsRegular) (hρ : ℵ₁ < ρ) :
    Pr (Order.succ ρ) ℵ₁ :=
  ShelahGuessing.pr_of_regular hr hρ (cover.meeting hρ.le)

end Formalizations.MeetingMADInner

#print axioms Formalizations.MeetingMADInner.countableCof_succ
#print axioms Formalizations.MeetingMADInner.good_stages_unbounded
#print axioms Formalizations.MeetingMADInner.exceptional_empty
#print axioms Formalizations.MeetingMADInner.exceptional_injection
#print axioms Formalizations.MeetingMADInner.regular_local_table