import InfinitaryCombinatorics.MAD.ReportConvergence
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Compactness and dimension of the reporting space

For an ultrafilter take two successive compact limits. For a sequence
take two successive subsequences instead. The same local convergence
lemma applies to both. The local map also pulls back clopen bases.
-/

namespace InfinitaryCombinatorics.MADTheory.ReportData
open Set Filter Topology

variable {K : Type} {V : K → Type} (d : ReportData V)
    [TopologicalSpace K] [∀ y, TopologicalSpace (V y)] [T2Space K]

theorem compact [CompactSpace K] [∀ y, CompactSpace (V y)]
    (coh : d.Coherent) : CompactSpace d.Point := by
  apply isCompact_univ_iff.mp
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro p _
  obtain ⟨a,_,ha⟩ := isCompact_univ.ultrafilter_le_nhds' (Ultrafilter.map d.head p) univ_mem
  obtain ⟨r,_,hr⟩ := isCompact_univ.ultrafilter_le_nhds'
    (Ultrafilter.map (d.reading a.1) p) univ_mem
  obtain ⟨z,hz⟩ := d.limit_of_local (f := id) (F := (p : Filter d.Point))
    (a := a) (r := r) coh ha hr
  exact ⟨z,mem_univ _,tendsto_id'.mp hz⟩

private theorem pair_limit {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [SeqCompactSpace A] [SeqCompactSpace B] (s : ℕ → A × B) :
    ∃ p : A × B, ∃ e : ℕ → ℕ, StrictMono e ∧ Tendsto (s ∘ e) atTop (𝓝 p) := by
  obtain ⟨a,e,he,ha⟩ := SeqCompactSpace.tendsto_subseq (fun n => (s n).1)
  obtain ⟨b,g,hg,hb⟩ := SeqCompactSpace.tendsto_subseq (fun n => (s (e n)).2)
  exact ⟨(a,b),e ∘ g,he.comp hg,(ha.comp hg.tendsto_atTop).prodMk_nhds hb⟩

theorem seqCompact [SeqCompactSpace K] [∀ y, SeqCompactSpace (V y)]
    (coh : d.Coherent) : SeqCompactSpace d.Point := by
  constructor
  intro s _
  obtain ⟨a,e,he,ha⟩ := pair_limit (d.head ∘ s)
  obtain ⟨r,g,hg,hr⟩ := pair_limit (d.reading a.1 ∘ s ∘ e)
  obtain ⟨z,hz⟩ := d.limit_of_local (f := s ∘ (e ∘ g)) (F := atTop)
    (a := a) (r := r) coh (ha.comp hg.tendsto_atTop) hr
  exact ⟨z,mem_univ _,e ∘ g,he.comp hg,hz⟩

theorem countablyCompact [FirstCountableTopology K] [∀ y, FirstCountableTopology (V y)]
    [CountablyCompactSpace K] [∀ y, CountablyCompactSpace (V y)]
    (coh : d.Coherent) : CountablyCompactSpace d.Point := by
  let : SeqCompactSpace d.Point := d.seqCompact coh
  infer_instance

private theorem zero_bits : ZeroDimensionalSpace (ℕ → Bool) := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool))
  rintro _ ⟨x,n,rfl⟩
  exact ⟨by rw [PiNat.cylinder_eq_pi]; exact isClosed_set_pi (fun _ _ => isClosed_singleton),
    PiNat.isOpen_cylinder _ _ _⟩

private theorem zero_prod {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [ZeroDimensionalSpace A] [ZeroDimensionalSpace B] : ZeroDimensionalSpace (A × B) := by
  apply ZeroDimensionalSpace.of_hasBasis
  rintro ⟨a,b⟩
  rw [nhds_prod_eq]
  refine ⟨_,_,_,?_,(nhds_basis_isClopen a).prod (nhds_basis_isClopen b)⟩
  exact fun _ h => h.1.1.prod h.2.1

theorem zeroDimensional [∀ y, T2Space (V y)]
    [ZeroDimensionalSpace K] [∀ y, ZeroDimensionalSpace (V y)]
    (coh : d.Coherent) : ZeroDimensionalSpace d.Point := by
  let : ZeroDimensionalSpace (ℕ → Bool) := zero_bits
  let : ZeroDimensionalSpace (K × (ℕ → Bool)) := zero_prod
  apply ZeroDimensionalSpace.of_hasBasis
  intro p
  let y := d.base p
  let : ZeroDimensionalSpace (Bool × V y) := zero_prod
  let : ZeroDimensionalSpace ((K × (ℕ → Bool)) × (Bool × V y)) := zero_prod
  rw [d.nhds_eq_local coh p]
  refine ⟨_,_,_,?_,(nhds_basis_isClopen (d.localMap y p)).comap (d.localMap y)⟩
  exact fun _ h => h.1.preimage (d.continuous_localMap y)

end InfinitaryCombinatorics.MADTheory.ReportData
