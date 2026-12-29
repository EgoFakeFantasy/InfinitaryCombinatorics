import InfinitaryCombinatorics.MAD.PositiveExhaustion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Bases

/-!
# Positive convergence from countable approximation of ultrafilter limits

A cluster point relative to an ideal can be realized by an ultrafilter
disjoint from the ideal. Countable approximation of that particular
limit reduces ordinary convergence to one positive pseudointersection.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Filter Topology TopologicalSpace

/-- A convergent ultrafilter refines a countably generated filter
converging to the same point. -/
def Bisequential (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (p : Ultrafilter X) (x : X), (p : Filter X) ≤ 𝓝 x →
    ∃ F : Filter X, F.IsCountablyGenerated ∧ (p : Filter X) ≤ F ∧ F ≤ 𝓝 x

/-- Only images of free ultrafilters on the index set are needed.
The approximating sets can depend on both the sequence and the ultrafilter. -/
def CountableUltraApprox (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (u : ℕ → X) (p : Ultrafilter ℕ), (p : Filter ℕ) ≤ cofinite →
    ∀ x : X, Tendsto u p (𝓝 x) →
      ∃ D : ℕ → Set ℕ, Antitone D ∧ (∀ n, D n ∈ p) ∧
        ∀ V ∈ 𝓝 x, ∃ n, D n ⊆ u ⁻¹' V

variable {X : Type*} [TopologicalSpace X]

theorem bisequential_of_firstCountable [FirstCountableTopology X] : Bisequential X :=
  fun _ x h => ⟨𝓝 x,inferInstance,h,le_rfl⟩

theorem Bisequential.countableUltraApprox (h : Bisequential X) : CountableUltraApprox X := by
  intro u p _ x hx
  obtain ⟨F,gen,le,conv⟩ := h (Ultrafilter.map u p) x hx
  obtain ⟨D,basis⟩ := isCountablyGenerated_iff_exists_antitone_basis.mp gen
  refine ⟨fun n => u ⁻¹' D n,fun _ _ l => preimage_mono (basis.antitone l),
    fun n => le (basis.mem n),?_⟩
  intro V hV
  obtain ⟨n,sub⟩ := basis.mem_iff.mp (conv hV)
  exact ⟨n,preimage_mono sub⟩

variable {J : SetIdeal ℕ} {Y : Set ℕ} {u : ℕ → X} {x : X}

theorem positive_cluster_iff :
    MapClusterPt x (dual J ⊓ 𝓟 Y) u ↔ ∀ V ∈ 𝓝 x, Positive J (Y ∩ u ⁻¹' V) := by
  rw [mapClusterPt_iff_frequently]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    frequently_inf_principal.trans (frequently_dual J)

/-- Keep the specified limit and the specified domain. Only finitely
many indices of Z may miss any given neighborhood of x. -/
theorem positive_converges_of_cluster (hj : Admissible J) (hp : PositivePseudointersections J)
    (h : CountableUltraApprox X) (cluster : ∀ V ∈ 𝓝 x, Positive J (Y ∩ u ⁻¹' V)) :
    ∃ Z ⊆ Y, Positive J Z ∧ ∀ V ∈ 𝓝 x, AlmostSubset Z (u ⁻¹' V) := by
  obtain ⟨p,le,conv⟩ := mapClusterPt_iff_ultrafilter.mp (positive_cluster_iff.mpr cluster)
  have base : (p : Filter ℕ) ≤ dual J := le.trans inf_le_left
  have mem : Y ∈ (p : Filter ℕ) := le_principal_iff.mp (le.trans inf_le_right)
  have free : (p : Filter ℕ) ≤ cofinite :=
    base.trans fun _ hs => hj.finite_small (mem_cofinite.mp hs)
  obtain ⟨D,down,large,cover⟩ := h u p free x conv
  have dec : Antitone (fun n => Y ∩ D n) :=
    fun _ _ l _ m => ⟨m.1,down l m.2⟩
  have pos (n : ℕ) : Positive J (Y ∩ D n) := by
    intro small
    have out : (Y ∩ D n)ᶜ ∈ dual J := by rwa [mem_dual,compl_compl]
    have inside : Y ∩ D n ∈ (p : Filter ℕ) := inter_mem mem (large n)
    exact (Filter.nonempty_of_mem (inter_mem inside (base out))).ne_empty (inter_compl_self _)
  obtain ⟨R,hr,sub⟩ := hp _ dec pos
  refine ⟨R ∩ Y,inter_subset_right,?_,?_⟩
  · intro small
    apply hr
    apply J.subset_small (J.union_small small (hj.finite_small (sub 0)))
    exact fun i hi => (em (i ∈ Y)).imp (fun m => ⟨hi,m⟩) (fun m => ⟨hi,fun a => m a.1⟩)
  intro V hV
  obtain ⟨n,inc⟩ := cover V hV
  exact (sub n).subset fun _ m => ⟨m.1.1,fun a => m.2 (inc a.2)⟩

theorem positive_cluster_compact [CompactSpace X] (hy : Positive J Y) (u : ℕ → X) :
    ∃ x, ∀ V ∈ 𝓝 x, Positive J (Y ∩ u ⁻¹' V) := by
  have : (dual J ⊓ 𝓟 Y).NeBot := inf_principal_neBot_iff.mpr fun U hu => by
    rw [inter_comm]
    exact (positive_iff_meets J Y).mp hy U hu
  obtain ⟨x,hx⟩ := exists_clusterPt_of_compactSpace (Filter.map u (dual J ⊓ 𝓟 Y))
  exact ⟨x,positive_cluster_iff.mp hx⟩

theorem positive_converges_compact [CompactSpace X] (hj : Admissible J)
    (hp : PositivePseudointersections J) (h : CountableUltraApprox X)
    (hy : Positive J Y) (u : ℕ → X) :
    ∃ Z ⊆ Y, Positive J Z ∧ ∃ x, ∀ V ∈ 𝓝 x, AlmostSubset Z (u ⁻¹' V) := by
  obtain ⟨x,hx⟩ := positive_cluster_compact hy u
  obtain ⟨Z,sub,pos,conv⟩ := positive_converges_of_cluster hj hp h hx
  exact ⟨Z,sub,pos,x,conv⟩

end InfinitaryCombinatorics.MADTheory
