import InfinitaryCombinatorics.MAD.ModuloConvergence
import InfinitaryCombinatorics.MAD.ActiveGenerators
import InfinitaryCombinatorics.MAD.ArbitraryWidth

/-!
# Positive convergence for bounded block width

Thin the row indices once for each column. A pseudointersection gives
one infinite set of rows on which every fixed column converges. A cluster
point of the column limits then sees arbitrarily many entries of one
block in each neighborhood. Different rows may use overlapping blocks.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Filter Topology

variable {X : Type*} [TopologicalSpace X]
  {C : ℕ → Set ℕ} {Y : Set ℕ} {A : Set (Set ℕ)}

section
variable (thin : ∀ u : ℕ → X, ∀ T : Set ℕ, T.Infinite →
  ∃ R ⊆ T, R.Infinite ∧ ∃ x, ∀ V ∈ 𝓝 x, AlmostSubset R (u ⁻¹' V))
include thin

/-- Simultaneous ordinary convergence on infinitely many rows of a
countable matrix. No countability condition on the topology is needed. -/
theorem simultaneous_of_subsequence (u : ℕ → ℕ → X) :
    ∃ D : Set ℕ, D.Infinite ∧ ∃ y : ℕ → X,
      ∀ i, ∀ V ∈ 𝓝 (y i), AlmostSubset D {n | u n i ∈ V} := by
  let W := {T : Set ℕ // T.Infinite}
  have hp := finiteSet_presentation.fsigma.positivePseudointersections
  have step (i : ℕ) (T : W) :
      ∃ R : W, R.val ⊆ T.val ∧ ∃ x, ∀ V ∈ 𝓝 x, AlmostSubset R.val {n | u n i ∈ V} := by
    obtain ⟨R,sub,pos,x,conv⟩ := thin (fun n => u n i) T.val T.property
    exact ⟨⟨R,pos⟩,sub,x,conv⟩
  choose next sub x conv using step
  let run : ℕ → W := Nat.rec (motive := fun _ => W) ⟨univ,infinite_univ⟩ next
  have dec : Antitone (fun n => (run n).val) :=
    antitone_nat_of_succ_le fun n => sub n (run n)
  obtain ⟨D,inf,almost⟩ := hp _ dec (fun n => (run n).property)
  exact ⟨D,inf,fun i => x i (run i),fun i V hv =>
    (almost (i+1)).trans (conv i (run i) V hv)⟩

/-- The cluster point argument only needs unbounded width on Y. -/
theorem blockWidth_cluster_of_subsequence
    (pos : Positive (blockWidth C) Y) (u : ℕ → X) :
    ∃ x, ∀ V ∈ 𝓝 x, Positive (blockWidth C) (Y ∩ u ⁻¹' V) := by
  have room (n : ℕ) : ∃ k, (Iic n).encard ≤ (Y ∩ C k).encard := by
    by_contra! narrow
    exact pos ⟨(Iic n).ncard,fun k => (narrow k).le.trans_eq (finite_Iic n).cast_ncard_eq.symm⟩
  choose k wide using room
  choose w into inj using fun n => (finite_Iic n).exists_injOn_of_encard_le (wide n)
  obtain ⟨D,inf,y,conv⟩ := simultaneous_of_subsequence thin fun n i => u (w n i)
  obtain ⟨R,_,many,x,hx⟩ := thin y _ infinite_univ
  refine ⟨x,?_⟩
  rintro V hv ⟨r,bound⟩
  obtain ⟨F,sub,fin,card⟩ := ((hx (interior V) (interior_mem_nhds.mpr hv)).infinite many).exists_subset_ncard_eq (r+1)
  have bad : (⋃ i ∈ F, D \ {n | u (w n i) ∈ V}).Finite :=
    fin.biUnion fun i hi => conv i V (mem_interior_iff_mem_nhds.mp (sub hi))
  obtain ⟨b,hb⟩ := fin.bddAbove
  obtain ⟨n,hn,late⟩ := (inf.sdiff bad).exists_gt b
  have inc : F ⊆ Iic n := fun _ hi => (hb hi).trans late.le
  have maps : MapsTo (w n) F ((Y ∩ u ⁻¹' V) ∩ C (k n)) := by
    intro i hi
    have mem : w n i ∈ Y ∩ C (k n) := into n (inc hi)
    refine ⟨⟨mem.1,?_⟩,mem.2⟩
    exact of_not_not fun miss => hn.2 (mem_iUnion₂.mpr ⟨i,hi,hn.1,miss⟩)
  have le := (encard_le_encard_of_injOn maps ((inj n).mono inc)).trans (bound (k n))
  rw [← fin.cast_ncard_eq,card,Nat.cast_le] at le
  exact Nat.not_succ_le_self r le

end

variable [CountablyCompactSpace X]

theorem CountableUltraApprox.subsequence_on (h : CountableUltraApprox X)
    (u : ℕ → X) (T : Set ℕ) (inf : T.Infinite) :
    ∃ R ⊆ T, R.Infinite ∧ ∃ x, ∀ V ∈ 𝓝 x, AlmostSubset R (u ⁻¹' V) := by
  have hj : Admissible (PcfProject.Ideal.finiteSet ℕ) :=
    ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩
  obtain ⟨x,hx⟩ := infinite_visits_on u inf
  obtain ⟨R,sub,pos,conv⟩ := positive_converges_of_cluster (Y := T) (u := u) (x := x)
    hj finiteSet_presentation.fsigma.positivePseudointersections h hx
  exact ⟨R,sub,pos,x,conv⟩

theorem CountableUltraApprox.simultaneous (h : CountableUltraApprox X) (u : ℕ → ℕ → X) :
    ∃ D : Set ℕ, D.Infinite ∧ ∃ y : ℕ → X,
      ∀ i, ∀ V ∈ 𝓝 (y i), AlmostSubset D {n | u n i ∈ V} :=
  simultaneous_of_subsequence h.subsequence_on u

theorem blockWidth_cluster (h : CountableUltraApprox X)
    (pos : Positive (blockWidth C) Y) (u : ℕ → X) :
    ∃ x, ∀ V ∈ 𝓝 x, Positive (blockWidth C) (Y ∩ u ⁻¹' V) :=
  blockWidth_cluster_of_subsequence h.subsequence_on pos u

/-- An ordinary almost disjoint family of any size may be adjoined.
The blocks may overlap and may be infinite. -/
theorem blockWidth_positive_converges (ha : ADFamily A)
    (h : CountableUltraApprox X) (hy : Positive (generatedMod (blockWidth C) A) Y) (u : ℕ → X) :
    ∃ Z ⊆ Y, Positive (generatedMod (blockWidth C) A) Z ∧
      ∃ x, ∀ V ∈ 𝓝 x, AlmostSubset Z (u ⁻¹' V) := by
  have proper : (blockWidth C).IsProper := fun sm =>
    hy (le_generatedMod _ _ _ ((blockWidth C).subset_small sm fun _ _ => trivial))
  have hj := blockWidth_admissible proper
  rw [← generatedMod_active (blockWidth C) A] at hy ⊢
  exact (adMod_active hj ha).generatedMod_converges hj
    (blockWidth_fsigma_any C).positivePseudointersections h hy u
    (fun _ _ pos => blockWidth_cluster h pos u)

end InfinitaryCombinatorics.MADTheory
