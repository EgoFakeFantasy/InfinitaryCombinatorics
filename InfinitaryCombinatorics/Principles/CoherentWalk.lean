import InfinitaryCombinatorics.Principles.WalkRho
import InfinitaryCombinatorics.Principles.CountableSquare
import InfinitaryCombinatorics.Principles.SpecialTree

/-! Nontriviality of the coherent family on ω₁. A global thread would
be finite-to-one on each proper initial segment, but some fibre is
cofinal and has a strict limit point. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u

theorem WalkRows.rho1_unthreaded {X : Type u} [LinearOrder X] [WellFoundedLT X]
    [NoMaxOrder X] [Nonempty X] (W : WalkRows X) (fin : W.FiniteCuts)
    (hc : ℵ₀ < Order.cof X) (f : X → ℕ) :
    ∃ z, {i | i < z ∧ f i ≠ W.rho1 fin i z}.Infinite := by
  let F (n : ULift.{u} ℕ) := {i | f i = n.down}
  have cof : IsCofinal (⋃ n, F n) := fun x =>
    ⟨x,mem_iUnion.mpr ⟨ULift.up (f x),rfl⟩,le_rfl⟩
  obtain ⟨n,hn⟩ := isCofinal_of_isCofinal_iUnion cof (by simpa using hc)
  obtain ⟨z,hz,_⟩ := (PcfProject.strictLimitPoints_isClub hc.ne' hn).isCofinal
    (Classical.arbitrary X)
  refine ⟨z,fun bad => no_acc_of_finite_cut
    (s := F n) (i := z) ((bad.union (W.rho1_sublevel fin z n.down)).subset ?_) hz⟩
  rintro i ⟨eq,iz⟩
  by_cases e : f i = W.rho1 fin i z
  · exact Or.inr ⟨iz,e.ge.trans (show f i = n.down from eq).le⟩
  exact Or.inl ⟨iz,e⟩

theorem coherent_family_omegaOne :
    let X := (ℵ₁ : Cardinal.{u}).ord.ToType
    ∃ e : X → X → ℕ, (∀ z n, {i | i < z ∧ e z i ≤ n}.Finite) ∧
      (∀ j z, j ≤ z → {i | i < j ∧ e z i ≠ e j i}.Finite) ∧
      ∀ f : X → ℕ, ∃ z, {i | i < z ∧ f i ≠ e z i}.Infinite := by
  dsimp only
  have sys := ((jensenSquare_aleph0.{u}).weak le_rfl).walkSystem le_rfl
  rw [succ_aleph0] at sys
  obtain ⟨W⟩ := sys
  let X := (ℵ₁ : Cardinal.{u}).ord.ToType
  let : NoMaxOrder X := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  let : Nonempty X := mk_ne_zero_iff.mp
    (by rw [mk_ord_toType]; exact (aleph0_pos.trans aleph0_lt_aleph_one).ne')
  have hc : ℵ₀ < Order.cof X := by
    rw [Ordinal.cof_toType,isRegular_aleph_one.cof_ord]
    exact aleph0_lt_aleph_one
  have fin := W.finiteCuts_of_countable le_rfl
  exact ⟨fun z i => W.rows.rho1 fin i z,W.rows.rho1_sublevel fin,
    W.rows.rho1_coherent fin,W.rows.rho1_unthreaded fin hc⟩

end InfinitaryCombinatorics
