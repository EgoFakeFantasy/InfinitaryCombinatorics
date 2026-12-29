import InfinitaryCombinatorics.MAD.ReportConvergence

/-!
# Soundness and detection of reports

A fresh limit forces almost all selected indices into its trace and
recovers both limits on the whole selected set. Conversely, infinitely
many visits to a trace force a report over the corresponding point
whenever this one coordinate converges.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Topology

theorem convergenceClass_unique {A : Type} [TopologicalSpace A] [T2Space A]
    {u : ℕ → A} {x y : A} {S : Set ℕ} (inf : S.Infinite)
    (hx : S ∈ convergenceClass u x) (hy : S ∈ convergenceClass u y) : x = y := by
  by_contra ne
  exact inf ((convergenceClass_orthogonal u ne hx hy).subset fun _ h => ⟨h,h⟩)

namespace ReportData
variable {K : Type} {V : K → Type} [TopologicalSpace K] [∀ y, TopologicalSpace (V y)]
    (d : ReportData V) {S : Set ℕ} {y : K} {t : V y} {p : d.Point}

theorem report_of_hit (lim : S ∈ convergenceClass d.seq p) (hit : (S ∩ d.P y).Infinite) :
    ∃ t : V y, d.report p = some ⟨y,t⟩ := by
  have active : (d.reading y p).1 = true := by
    by_contra off
    have fin := lim _ ((d.isClopen_fibre y).isClosed.isOpen_compl.mem_nhds off)
    apply hit
    exact fin.subset fun n hn => ⟨hn.1,fun no => no ((d.reading_isolated y n).mpr hn.2)⟩
  cases p with
  | isolated n =>
    have near := lim _ ((d.isOpen_isolated n).mem_nhds (mem_singleton _))
    have many : (d.seq ⁻¹' {d.seq n}).Infinite := near.infinite (hit.mono inter_subset_left)
    exfalso
    apply many
    apply (finite_singleton n).subset
    intro m hm
    change Point.isolated (d := d) m = .isolated n at hm
    exact Point.isolated.inj hm
  | old => simp [reading] at active
  | fresh z w =>
    by_cases eq : z = y
    · subst z
      exact ⟨w,rfl⟩
    simp [reading,eq] at active

/-- A neighborhood of an active reading simultaneously tests the trace
and the corresponding term of the dependent sequence. -/
private theorem fresh_test (lim : S ∈ convergenceClass d.seq (.fresh y t))
    (W : Set (V y)) (hw : W ∈ 𝓝 t) : AlmostSubset S (d.P y ∩ d.v y ⁻¹' W) := by
  have nb : ({true} : Set Bool) ×ˢ W ∈ 𝓝 (d.reading y (.fresh y t)) := by
    rw [d.reading_fresh]
    exact prod_mem_nhds ((isOpen_discrete _).mem_nhds (mem_singleton _)) hw
  have test := tendsto_def.mp ((d.continuous_reading y).tendsto (.fresh y t)) _ nb
  apply (lim _ test).trans
  apply almostSubset_of_subset
  intro n hn
  change d.reading y (d.seq n) ∈ ({true} : Set Bool) ×ˢ W at hn
  have m := (d.reading_isolated y n).mp hn.1
  refine ⟨m,?_⟩
  change d.v y n ∈ W
  simpa [reading,seq,m] using hn.2

/-- No common convergence assumption on the other coordinates is needed. -/
theorem report_sound (coh : d.Coherent) (lim : S ∈ convergenceClass d.seq p)
    (msg : d.report p = some ⟨y,t⟩) :
    AlmostSubset S (d.P y) ∧ S ∈ convergenceClass d.u y ∧ S ∈ convergenceClass (d.v y) t := by
  have eq : p = .fresh y t := by
    cases p with
    | isolated => simp [report] at msg
    | old => simp [report] at msg
    | fresh z w =>
      exact congrArg (fun a : Sigma V => Point.fresh (d := d) a.1 a.2) (Option.some.inj msg)
  subst p
  have sub := (d.fresh_test lim _ Filter.univ_mem).trans (almostSubset_of_subset inter_subset_left)
  exact ⟨sub,convergenceClass_down (coh y) sub,fun W hw =>
    (d.fresh_test lim W hw).trans (almostSubset_of_subset inter_subset_right)⟩

end ReportData
end InfinitaryCombinatorics.MADTheory
