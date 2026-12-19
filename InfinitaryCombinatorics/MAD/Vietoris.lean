import InfinitaryCombinatorics.MAD.Psi
import InfinitaryCombinatorics.MAD.FinIntersection
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The actual Vietoris hyperspace and pseudocompactness

The points are **all nonempty closed sets**, not just the compact sets.
Use the topology induced by mathlib's `TopologicalSpace.vietoris`, not the
Hausdorff distance topology on `Closeds`. Pseudocompactness is tested by
continuous real-valued functions. The lemmas below allow one to pass from
that definition to the tests needed for Isbell–Mrówka hyperspaces.
-/
namespace InfinitaryCombinatorics
open Set Topology TopologicalSpace Filter

/-- Every continuous real-valued function is bounded. -/
def Pseudocompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → ℝ, Continuous f → ∃ b : ℝ, ∀ x, |f x| ≤ b

variable {X : Type*} [TopologicalSpace X]

/-- Distinct clopen singletons with no cluster point would support
a locally constant, unbounded sequence of spikes. -/
theorem Pseudocompact.cluster (h : Pseudocompact X) {s : ℕ → X}
    (hinj : Function.Injective s) (hc : ∀ n, IsClopen {s n}) :
    ∃ x, MapClusterPt x atTop s := by
  classical
  by_contra! hn
  obtain ⟨g,hg⟩ := Function.injective_iff_hasLeftInverse.mp hinj
  let f : X → ℝ := fun x => if x ∈ range s then (g x : ℝ) else 0
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range s
    · obtain ⟨n,rfl⟩ := hx
      apply (continuousAt_const (y := f (s n))).congr_of_eventuallyEq
      filter_upwards [(hc n).2.mem_nhds (mem_singleton (s n))] with y hy
      rw [mem_singleton_iff.mp hy]
    · obtain ⟨U,hU,hb⟩ : ∃ U ∈ 𝓝 x, ¬ ∃ᶠ n in atTop, s n ∈ U := by
        by_contra hh
        exact hn x (mapClusterPt_iff_frequently.2 fun U hU => not_not.mp fun hu => hh ⟨U,hU,hu⟩)
      rw [not_frequently, eventually_atTop] at hb
      obtain ⟨N,hN⟩ := hb
      have hsmall : ∀ᶠ y in 𝓝 x, ∀ n ∈ Set.Iio N, y ∉ ({s n} : Set X) := by
        refine (eventually_all_finite (finite_Iio N)).2 fun n _ => ?_
        exact (hc n).1.isOpen_compl.mem_nhds (fun he => hx ⟨n,(mem_singleton_iff.mp he).symm⟩)
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hU,hsmall] with y hy h
      have hnot : y ∉ range s := by
        rintro ⟨n,rfl⟩
        exact (lt_or_ge n N).elim (fun hl => h n hl rfl) (fun hl => hN n hl hy)
      exact if_neg hnot
  obtain ⟨b,hb⟩ := h f hf
  obtain ⟨n,hn'⟩ := exists_nat_gt b
  have hle := (le_abs_self _).trans (hb (s n))
  simp only [f,mem_range_self,if_true,hg n] at hle
  exact hn'.not_ge hle

/-- It suffices to find cluster points for sequences from a dense subspace. -/
theorem Pseudocompact.of_dense {ι : Type*} {d : ι → X} (hd : DenseRange d)
    (h : ∀ s : ℕ → ι, ∃ x, MapClusterPt x atTop (d ∘ s)) :
    Pseudocompact X := by
  intro f hf
  by_contra! hn
  choose s hs using fun n : ℕ =>
    hd.exists_mem_open (isOpen_lt (continuous_const (y := (n : ℝ))) hf.abs)
      (show {x | (n : ℝ) < |f x|}.Nonempty from hn n)
  obtain ⟨x,hx⟩ := h s
  obtain ⟨N,hN⟩ := exists_nat_gt |f x|
  obtain ⟨n,hnn,hnx⟩ := frequently_atTop.mp
    (mapClusterPt_iff_frequently.mp hx _
      ((isOpen_lt hf.abs continuous_const).mem_nhds hN)) N
  exact (show (n : ℝ) < |f (d (s n))| from hs n).not_ge
    (le_trans (le_of_lt (show |f (d (s n))| < (N : ℝ) from hnx)) (Nat.cast_le.mpr hnn))

/-- Subsequence-free ultrafilter characterization; `p ≤ atTop` expresses freeness. -/
theorem cluster_iff_ultrafilter {s : ℕ → X} {x : X} :
    MapClusterPt x atTop s ↔
      ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop ∧ Tendsto s (p : Filter ℕ) (𝓝 x) := by
  rw [MapClusterPt, ClusterPt, ← Filter.push_pull', map_neBot_iff, ← exists_ultrafilter_iff]
  simp_rw [le_inf_iff, ← map_le_iff_le_comap, Tendsto, and_comm]

/-- Vietoris hyperspace of nonempty closed subsets. -/
def Exp (X : Type*) [TopologicalSpace X] := {K : Set X // K.Nonempty ∧ IsClosed K}

namespace Exp

def points (K : Exp X) : Set X := K.val

theorem nonempty (K : Exp X) : K.points.Nonempty := K.property.1

theorem closed (K : Exp X) : IsClosed K.points := K.property.2

@[ext] theorem ext {K L : Exp X} (h : K.points = L.points) : K = L :=
  Subtype.ext h

instance : TopologicalSpace (Exp X) := induced points (TopologicalSpace.vietoris X)

attribute [local instance] TopologicalSpace.vietoris

theorem continuous_points : Continuous (points (X := X)) := continuous_induced_dom

theorem isOpen_upper {U : Set X} (h : IsOpen U) : IsOpen {K : Exp X | K.points ⊆ U} :=
  h.powerset_vietoris.preimage continuous_points

theorem isOpen_hit {U : Set X} (h : IsOpen U) :
    IsOpen {K : Exp X | (K.points ∩ U).Nonempty} :=
  (vietoris.isOpen_inter_nonempty_of_isOpen h).preimage continuous_points

/-- A neighbourhood can be tested by finitely many lower hits
and one upper containment in their union. -/
theorem neighbourhood {K : Exp X} {V : Set (Exp X)} (h : V ∈ 𝓝 K) :
    ∃ u : Set (Set X), u.Finite ∧ (∀ U ∈ u, IsOpen U) ∧ K.points ⊆ ⋃₀ u ∧
      (∀ U ∈ u, (K.points ∩ U).Nonempty) ∧
      ∀ L : Exp X, L.points ⊆ ⋃₀ u → (∀ U ∈ u, (L.points ∩ U).Nonempty) → L ∈ V := by
  rw [show 𝓝 K = comap points (𝓝 K.points) from nhds_induced points K] at h
  obtain ⟨W,hW,hw⟩ := mem_comap.mp h
  obtain ⟨_,⟨u,⟨hu,ho⟩,rfl⟩,⟨hk,hh⟩,hs⟩ := vietoris.isTopologicalBasis.mem_nhds_iff.mp hW
  exact ⟨u,hu,ho,hk,hh,fun _ he hi => hw (hs ⟨he,hi⟩)⟩

theorem tendsto_iff {ι : Type*} {s : ι → Exp X} {p : Filter ι} {K : Exp X} :
    Tendsto s p (𝓝 K) ↔
      (∀ U : Set X, IsOpen U → K.points ⊆ U → ∀ᶠ n in p, (s n).points ⊆ U) ∧
      (∀ U : Set X, IsOpen U → (K.points ∩ U).Nonempty →
        ∀ᶠ n in p, ((s n).points ∩ U).Nonempty) := by
  constructor
  · intro h
    exact ⟨fun _ ho hk => h.eventually ((isOpen_upper ho).mem_nhds hk),
      fun _ ho hk => h.eventually ((isOpen_hit ho).mem_nhds hk)⟩
  · rintro ⟨hu,hh⟩ V hv
    obtain ⟨u,hf,ho,hs,hi,hsub⟩ := neighbourhood hv
    have hhit : ∀ᶠ n in p, ∀ U ∈ u, ((s n).points ∩ U).Nonempty :=
      (eventually_all_finite hf).2 fun U hU => hh U (ho U hU) (hi U hU)
    change ∀ᶠ n in p, s n ∈ V
    filter_upwards [hu _ (isOpen_sUnion ho) hs, hhit] with n hn he
    exact hsub (s n) hn he

/-- Finite sets of clopen points are clopen points of the hyperspace. -/
theorem isClopen_singleton {K : Exp X} (hf : K.points.Finite)
    (hc : ∀ x ∈ K.points, IsClopen {x}) : IsClopen {K} := by
  have h : ({K} : Set (Exp X)) = {L | L.points ⊆ K.points} ∩
      ⋂ x ∈ K.points, {L : Exp X | (L.points ∩ {x}).Nonempty} := by
    ext L
    simp only [mem_singleton_iff,mem_inter_iff,mem_setOf_eq,mem_iInter₂,
      inter_singleton_nonempty]
    exact ⟨fun he => he ▸ ⟨Subset.rfl,Subset.rfl⟩,fun ⟨h₁,h₂⟩ => ext (Subset.antisymm h₁ h₂)⟩
  rw [h]
  have ho : IsOpen K.points := isOpen_iff_mem_nhds.2 fun x hx =>
    mem_of_superset ((hc x hx).2.mem_nhds rfl) (singleton_subset_iff.mpr hx)
  exact ⟨(K.closed.powerset_vietoris.preimage continuous_points).inter
    (isClosed_biInter fun x hx =>
      (vietoris.isClosed_inter_nonempty_of_isClosed (hc x hx).1).preimage continuous_points),
    (isOpen_upper ho).inter (hf.isOpen_biInter fun x hx => isOpen_hit (hc x hx).2)⟩

end Exp
end InfinitaryCombinatorics
