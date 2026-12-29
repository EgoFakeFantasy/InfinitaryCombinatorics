import InfinitaryCombinatorics.MAD.CountableFUFin
import InfinitaryCombinatorics.MAD.PositiveLimits
import InfinitaryCombinatorics.MAD.FSigmaDiagonal

/-!
# Positive convergence for arbitrary Fσ ideals from finite-set selection

Combine witnesses for the first m+1 closed-set tests on the first m+1
traces into a single finite packet. Its cardinality can depend on the
neighborhood. Along the selected levels every fixed test on every fixed
trace is eventually included.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Topology SetIdeal

variable {X : Type*} [TopologicalSpace X] [T1Space X] {u : ℕ → X} {x : X}
    {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Y : Set ℕ}

/-- Realize one prescribed limit while retaining every prescribed
positive trace. The trace sets can overlap arbitrarily. -/
theorem CountableFUFin.positive_traces (h : CountableFUFin X) (hf : FSigma J)
    (B : ℕ → Set ℕ)
    (cluster : ∀ i, ∀ V ∈ 𝓝 x, Positive J ((Y ∩ B i) ∩ u ⁻¹' V)) :
    ∃ Z ⊆ Y, (∀ i, Positive J (Z ∩ B i)) ∧
      ∀ V ∈ 𝓝 x, AlmostSubset Z (u ⁻¹' V) := by
  obtain ⟨F,tests⟩ := hf.blockers
  let P (m : ℕ) := {s : Finset ℕ | (s : Set ℕ) ⊆ Y ∧
    ∀ i ≤ m, ∀ r ≤ m, ∃ t ∈ F r, (t : Set ℕ) ⊆ (s : Set ℕ) ∩ B i}
  have net (m : ℕ) (V : Set X) (hv : V ∈ 𝓝 x) :
      ∃ s ∈ P m, (s : Set ℕ) ⊆ u ⁻¹' V := by
    choose t mem sub using fun i => (tests _).mp (cluster i V hv)
    let R := Finset.range (m + 1)
    let s := R.biUnion fun i => R.biUnion (t i)
    have inside : (s : Set ℕ) ⊆ Y ∩ u ⁻¹' V := by
      intro j hj
      obtain ⟨i,_,hr⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨r,_,ht⟩ := Finset.mem_biUnion.mp hr
      exact ⟨(sub i r ht).1.1,(sub i r ht).2⟩
    refine ⟨s,⟨inside.trans inter_subset_left,?_⟩,inside.trans inter_subset_right⟩
    intro i hi r hr
    refine ⟨t i r,mem i r,fun j hj => ⟨?_,(sub i r hj).1.2⟩⟩
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
      Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr (Nat.lt_succ_of_le hr),hj⟩⟩
  obtain ⟨m,mono,p,mem,conv⟩ := h.diagonal u x P net
  let Z := ⋃ n ∈ (univ : Set ℕ), (p n : Set ℕ)
  refine ⟨Z,?_,?_,packet_union_converges (p := p) (S := univ) ?_⟩
  · intro j hj
    obtain ⟨n,_,ht⟩ := mem_iUnion₂.mp hj
    exact (mem n).1 ht
  · intro i
    apply (tests _).mpr
    intro r
    let n := max i r
    obtain ⟨t,ht,sub⟩ := (mem n).2 i ((le_max_left _ _).trans (mono.id_le n))
      r ((le_max_right _ _).trans (mono.id_le n))
    exact ⟨t,ht,fun _ hj => ⟨mem_iUnion₂.mpr ⟨n,mem_univ _,(sub hj).1⟩,(sub hj).2⟩⟩
  intro V hv
  obtain ⟨N,tail⟩ := eventually_atTop.1 (conv V hv)
  exact ⟨N,fun n _ ge => tail n ge⟩

theorem CountableFUFin.fsigma_converges (h : CountableFUFin X) (hf : FSigma J)
    (cluster : ∀ V ∈ 𝓝 x, Positive J (Y ∩ u ⁻¹' V)) :
    ConvergesInside J u Y x := by
  obtain ⟨Z,sub,pos,conv⟩ := h.positive_traces (Y := Y) (u := u) (x := x) hf
    (fun _ => univ) (by simpa only [inter_univ] using fun (_ : ℕ) => cluster)
  exact ⟨Z,sub,by simpa only [inter_univ] using pos 0,conv⟩

/-- No cardinal bound on the almost disjoint family is needed. -/
theorem CountableFUFin.realize_cluster (h : CountableFUFin X) (ha : ADMod J A)
    (hj : Admissible J) (hf : FSigma J)
    (cluster : ∀ V ∈ 𝓝 x, Positive (generatedMod J A) (Y ∩ u ⁻¹' V)) :
    ConvergesInside (generatedMod J A) u Y x := by
  let F := {a ∈ A | ConvergesInside J u (Y ∩ a) x}
  rcases F.finite_or_infinite with fin | inf
  · exact ha.finite_traces_converge (fun _ _ => h.fsigma_converges hf) cluster fin
  let e : ℕ ↪ F := inf.natEmbedding F
  obtain ⟨Z,sub,pos,conv⟩ := h.positive_traces (Y := Y) (u := u) (x := x) hf
    (fun i => (e i).val) (fun i => (e i).property.2.cluster hj)
  refine ⟨Z,sub,?_,conv⟩
  intro small
  have inj : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  apply infinite_range_of_injective inj
  apply (ha.supportMod_finite (s := Z) small).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨(e i).property.1,pos i⟩

theorem ADMod.fsigma_converges_iff (ha : ADMod J A) (hj : Admissible J) (hf : FSigma J)
    (h : CountableUltraApprox X ∨ CountableFUFin X) :
    ConvergesInside (generatedMod J A) u Y x ↔
      ∀ V ∈ 𝓝 x, Positive (generatedMod J A) (Y ∩ u ⁻¹' V) := by
  constructor
  · intro conv
    have proper : (generatedMod J A).IsProper := by
      obtain ⟨Z,_,pos,_⟩ := conv
      exact fun sm => pos ((generatedMod J A).subset_small sm fun _ _ => trivial)
    exact conv.cluster (generatedMod_admissible hj proper)
  intro cluster
  rcases h with ultr | net
  · have proper : (generatedMod J A).IsProper := fun sm =>
      cluster univ univ_mem ((generatedMod J A).subset_small sm fun _ _ => trivial)
    exact positive_converges_of_cluster (generatedMod_admissible hj proper)
      (ha.generatedMod_pPlus hj hf.positivePseudointersections) ultr cluster
  exact net.realize_cluster ha hj hf cluster

theorem ADMod.fsigma_positive_limit [CompactSpace X] (ha : ADMod J A)
    (hj : Admissible J) (hf : FSigma J) (h : CountableUltraApprox X ∨ CountableFUFin X)
    (pos : Positive (generatedMod J A) Y) (u : ℕ → X) :
    ∃ x, ConvergesInside (generatedMod J A) u Y x := by
  obtain ⟨x,cluster⟩ := positive_cluster_compact pos u
  exact ⟨x,(ha.fsigma_converges_iff hj hf h).mpr cluster⟩

end InfinitaryCombinatorics.MADTheory
