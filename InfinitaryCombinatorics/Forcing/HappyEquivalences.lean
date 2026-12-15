import InfinitaryCombinatorics.Forcing.HappyConverse
import InfinitaryCombinatorics.MAD.Gaunt

/-!
# The five tests for a Ramsey ultrafilter, and pure decision

Mathias, *Happy families*, Theorem 9.31, all five properties of the
same free ultrafilter. The algebra is the regular-open completion of
the positive-reservoir order. We add the pure-decision test by encoding
the color of the first two points in one Boolean value.
-/
namespace InfinitaryCombinatorics.Forcing.HappyMathias

open Set SetIdeal

variable {J : SetIdeal ℕ}

def PureDecision (J : SetIdeal ℕ) : Prop :=
  ∀ (p : Condition J) (b : Completion (Condition J)),
    ∃ q ≤ p, q.val.stem = p.val.stem ∧ (cone q ≤ b ∨ cone q ≤ bᶜ)

theorem stem_eq_of_compatible {p q : Condition J} (h : Compatible p q)
    (he : p.val.stem.card = q.val.stem.card) : p.val.stem = q.val.stem := by
  obtain ⟨r,hp,hq⟩ := h
  by_cases hsub : p.val.stem ⊆ q.val.stem
  · exact Finset.eq_of_subset_of_card_le hsub he.ge
  obtain ⟨i,hi,ni⟩ := Finset.not_subset.mp hsub
  suffices sub : q.val.stem ⊆ p.val.stem from
    (Finset.eq_of_subset_of_card_le sub he.le).symm
  intro j hj
  by_contra nj
  exact (p.val.later i hi j (hp.2.2 _ (hq.1 hj) nj)).not_ge
    (q.val.later j hj i (hq.2.2 _ (hp.1 hi) ni)).le

theorem PureDecision.ramsey (h : PureDecision J) (hj : J.Admissible)
    (hu : J.IsUltrafilterDual) : RamseyFilter J.dual := by
  intro c
  let p : Condition J := ⟨⟨∅,univ,infinite_univ,by simp⟩,hj.1⟩
  let D := {q : Condition J | q.val.stem.card = 2 ∧
    c.Monochromatic (q.val.stem : Set ℕ) true}
  let b := ⨆ d ∈ D, cone d
  obtain ⟨q,_,em,dec⟩ := h p b
  change q.val.stem = ∅ at em
  have pair {i j} (hi : i ∈ q.val.pool) (hj' : j ∈ q.val.pool) :
      ∃ r ≤ q, r.val.stem = {i,j} := by
    obtain ⟨r,l,e⟩ := extend_finset hj q {i,j} (by
      intro n hn
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl|rfl <;> assumption)
    exact ⟨r,l,by simpa [em] using e⟩
  refine ⟨q.val.pool,(hu.small_or_compl_small _).resolve_left q.property,?_⟩
  rcases dec with dec|dec
  · refine ⟨true,fun i hi j hj' ne => ?_⟩
    obtain ⟨r,l,e⟩ := pair hi hj'
    have pos : cone r ⊓ b ≠ ⊥ := by
      exact fun f => cone_pos r ((inf_eq_left.mpr ((cone_mono l).trans dec)).symm.trans f)
    obtain ⟨d,hd⟩ := positive_inf_join pos
    obtain ⟨m,con⟩ := positive_inf_join hd
    have eq := stem_eq_of_compatible (cone_compat.mp con) (by rw [e,m.1]; simp [ne])
    exact m.2 i (by rw [← eq,e]; simp) j (by rw [← eq,e]; simp) ne
  refine ⟨false,fun i hi j hj' ne => ?_⟩
  cases eij : c.color i j with
  | false => rfl
  | true =>
    obtain ⟨r,l,e⟩ := pair hi hj'
    have m : r ∈ D := by
      refine ⟨by rw [e]; simp [ne],?_⟩
      intro u hu' v hv' nv
      simp only [e,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hu' hv'
      rcases hu' with rfl|rfl <;> rcases hv' with rfl|rfl
      · exact (nv rfl).elim
      · exact eij
      · exact (c.symm _ _).trans eij
      · exact (nv rfl).elim
    have lb : cone r ≤ b := le_iSup_of_le r (le_iSup_of_le m le_rfl)
    exact (cone_pos r (bot_unique ((le_inf lb ((cone_mono l).trans dec)).trans
      inf_compl_eq_bot.le))).elim

theorem happy_iff_pure_decision (hj : J.Admissible) (hu : J.IsUltrafilterDual) :
    J.Happy ↔ PureDecision J :=
  ⟨pure_decision,fun h => (happy_iff_selective hj hu).mpr (h.ramsey hj hu).selective⟩

/-- Theorem 9.31 as equivalences with a common left hand side, plus
the pure-decision test. Only the third clause uses Boolean names. -/
theorem ramsey_ultrafilter_tests (hj : J.Admissible) (hu : J.IsUltrafilterDual) :
    (J.Happy ↔ RamseyFilter J.dual) ∧
    (J.Happy ↔ ∀ x y : ℕ → Completion (Condition J),
      genericValue J x ⊓ infiniteValue y ⊓ subsetValue y x ≤ genericValue J y) ∧
    (J.Happy ↔ J.AnalyticRamsey) ∧
    (J.Happy ↔ J.MeetsTallGaunt) ∧
    (J.Happy ↔ PureDecision J) :=
  ⟨(happy_iff_selective hj hu).trans (ramsey_iff_selective hu hj).symm,
    happy_iff_hereditary hj hu,happy_iff_analytic_ramsey hj hu,
    happy_iff_meets_tall_gaunt hj hu,happy_iff_pure_decision hj hu⟩

end InfinitaryCombinatorics.Forcing.HappyMathias
