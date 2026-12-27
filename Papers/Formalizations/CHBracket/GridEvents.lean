import Formalizations.CHBracket.UltraSystem

/-!
# Exact evaluation of the second lift on coded tables

Weak amenability makes the set of successful rows measurable.
The Boolean refinements witnessing a failure are chosen jointly
as a table, so they too define a condition in the upper system.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Family Plan

variable [M.Prepared] [M.Basic]

theorem grid_exact {b : Stage κ → Stage κ → B κ} (good : M.Grid b) :
    M.upperTable.ExactOn (fun i => M.H (b i)) := by
  intro p fail
  obtain ⟨a,ca,ea⟩ := M.coded_top.mp p.coded
  let test (i j) := cone (a i j) ≤ b i j
  have tests : M.Grid test := Basic.below.grid ca good
  have bad : ∀ᶠ i in M.U, ¬ ∀ᶠ j in M.U, test i j := by
    refine (M.dichotomy tests.limit).resolve_left fun l => fail ?_
    refine l.mono fun i u => M.write ?_
    exact ((ea i).and u).mono fun j e => (cone_mono e.1.le).trans e.2
  obtain ⟨q,cq,eq⟩ := M.lift_rows (Basic.refine.grid ca good)
  have sub (i) : q i ≤ p.row i := by
    apply M.order.mpr
    filter_upwards [eq i,ea i] with j e u
    exact e.le.trans ((find_below _ _).choose_spec.1.trans_eq u.symm)
  refine ⟨⟨q,cq⟩,Eventually.of_forall sub,?_⟩
  refine bad.mono fun i h => ?_
  change cone (q i) ≤ (M.H (b i))ᶜ
  rw [← map_compl']
  apply M.write
  filter_upwards [eq i,(M.dichotomy (tests.row i)).resolve_left h] with j e u
  exact (cone_mono e.le).trans ((find_below _ _).choose_spec.2 u)

theorem grid_read (p : M.UStage ⊤) {b : Stage κ → Stage κ → B κ} (good : M.Grid b) :
    cone p ≤ M.upperTable.lift (fun i => M.H (b i)) ↔
      ∀ᶠ i in M.U, cone (p.row i) ≤ M.H (b i) :=
  M.upperTable.read p (M.grid_exact good)

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
