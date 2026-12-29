import InfinitaryCombinatorics.MAD.PositiveConvergence
import InfinitaryCombinatorics.MAD.ModuloPPlus
import InfinitaryCombinatorics.Invariants.Category

/-!
# A single Cantor point tests positive pseudointersections

The all-true point encodes a decreasing sequence of positive sets.
Its prescribed limit retains every level modulo a finite error.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Filter Topology

variable {J : SetIdeal ℕ}

/-- It suffices to realize positive cluster points at the all-true vector
of Cantor space, with ordinary convergence along a positive set. -/
theorem positivePseudointersections_iff_cantor_cluster (hj : Admissible J) :
    PositivePseudointersections J ↔
      ∀ u : ℕ → ℕ → Bool,
        (∀ V ∈ 𝓝 (fun _ : ℕ => true), Positive J (u ⁻¹' V)) →
        ∃ Z, Positive J Z ∧ ∀ V ∈ 𝓝 (fun _ : ℕ => true), AlmostSubset Z (u ⁻¹' V) := by
  constructor
  · intro hp u cluster
    have full : ∀ V ∈ 𝓝 (fun _ : ℕ => true), Positive J (univ ∩ u ⁻¹' V) := by
      simpa only [univ_inter] using cluster
    obtain ⟨Z,_,hz,conv⟩ := positive_converges_of_cluster (u := u) (x := fun _ : ℕ => true)
      (Y := univ) hj hp (Bisequential.countableUltraApprox bisequential_of_firstCountable) full
    exact ⟨Z,hz,conv⟩
  classical
  intro realize D down pos
  let u (n k : ℕ) := decide (n ∈ D k)
  let x : ℕ → Bool := fun _ => true
  have bit (n k : ℕ) : u n k = x k ↔ n ∈ D k := by simp [u,x]
  have cluster : ∀ V ∈ 𝓝 x, Positive J (u ⁻¹' V) := by
    intro V hv
    obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp hv
    obtain ⟨k,inside⟩ := Invariants.Cichon.cylinder_inside op mem
    intro small
    apply pos k
    apply J.subset_small small
    intro n hn
    have hit : u n ∈ PiNat.cylinder x k :=
      fun i hi => (bit n i).mpr (down hi.le hn)
    exact sub (inside hit)
  obtain ⟨Z,hz,conv⟩ := realize u cluster
  refine ⟨Z,hz,fun k => ?_⟩
  have nh : PiNat.cylinder x (k+1) ∈ 𝓝 x :=
    (PiNat.isOpen_cylinder _ _ _).mem_nhds (PiNat.self_mem_cylinder _ _)
  refine (conv _ nh).trans (almostSubset_of_subset ?_)
  intro n hn
  have hit : u n ∈ PiNat.cylinder x (k+1) := hn
  exact (bit n k).mp (hit k (Nat.lt_succ_self k))

/-- The cluster hypothesis itself guarantees properness of the generated
ideal, even for a finite family of generators. -/
theorem ADMod.cantor_converges_of_cluster {A : Set (Set ℕ)} (ha : ADMod J A)
    (hj : Admissible J) (fs : FSigma J) (u : ℕ → ℕ → Bool)
    (cluster : ∀ V ∈ 𝓝 (fun _ : ℕ => true), Positive (generatedMod J A) (u ⁻¹' V)) :
    ∃ Z, Positive (generatedMod J A) Z ∧
      ∀ V ∈ 𝓝 (fun _ : ℕ => true), AlmostSubset Z (u ⁻¹' V) := by
  have proper : (generatedMod J A).IsProper :=
    fun small => cluster univ univ_mem ((generatedMod J A).subset_small small fun _ _ => trivial)
  exact (positivePseudointersections_iff_cantor_cluster (generatedMod_admissible hj proper)).mp
    (ha.generatedMod_pPlus hj fs.positivePseudointersections) u cluster

end InfinitaryCombinatorics.MADTheory
