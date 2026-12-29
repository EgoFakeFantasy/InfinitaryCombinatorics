import InfinitaryCombinatorics.MAD.JointPositiveTraces
import InfinitaryCombinatorics.MAD.CommonPacketThreshold

/-!
# A single projection for a centered family of trace conditions

Use the constant chain on the common positive pseudointersection
to project every restricted index ideal onto Fin.
In particular every infinite union of the resulting finite blocks
works simultaneously for all the prescribed maps.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants
open PcfProject.Ideal (finiteSet)

variable {I R : Type} {J : I → SetIdeal ℕ} {A : I → Set (Set ℕ)}
    {Y : I → Set ℕ} {p : I → ℕ → ℕ} {X : Set ℕ} {T : R → Set ℕ}

theorem joint_trace_projection (si : #I < pseudoIntersectionNumber)
    (sr : #R < pseudoIntersectionNumber) (ad : ∀ i, Admissible (J i))
    (fs : ∀ i, FSigma (J i)) (ha : ∀ i, ADMod (J i) (A i))
    (fto : ∀ i, FiniteToOne (p i))
    (center : ∀ i, ∀ s : Set R, s.Finite → Positive (generatedMod (J i) (A i))
      (Y i ∩ p i ⁻¹' {k ∈ X | ∀ r ∈ s, k ∈ T r})) :
    ∃ Z ⊆ X, (∀ r, AlmostSubset Z (T r)) ∧ ∃ q : ℕ → ℕ, FiniteToOne q ∧
      ∀ (i : I) (B : Set ℕ), Positive (generatedMod (J i) (A i))
        (Y i ∩ p i ⁻¹' (Z ∩ q ⁻¹' B)) ↔ B.Infinite := by
  obtain ⟨W,sub,thin,pos⟩ := joint_positive_traces si sr ad fs ha center
  let K (i) := generatedMod (J i) (A i)
  let L (i) := indexIdeal (K i) (p i) (Y i)
  have sb := si.trans_le (tower_bounds.1.trans
    (tower_bounds.2.trans distributivity_le_bounding))
  have hy (i) : Positive (K i) (Y i) :=
    fun sm => pos i ((K i).subset_small sm fun _ m => m.1)
  have ok (i) : Admissible (K i) := generatedMod_admissible (ad i)
    (fun sm => hy i ((K i).subset_small sm fun _ _ => trivial))
  have fib (i n) : (K i).Small (· ∈ p i ⁻¹' Iio n) :=
    (ok i).finite_small (fto i _ (finite_Iio n))
  obtain ⟨Z,zw,_,q,fq,read⟩ := common_projection_along (K := L) (D := fun _ => W)
    antitone_const sb (fun i => indexIdeal_admissible (ok i) (hy i) (fto i))
    (fun i => (ha i).index_packets (ad i) (fs i) (fib i) antitone_const (fun _ => pos i))
  refine ⟨Z,zw.trans sub,fun r => (thin r).subset fun _ m => ⟨zw m.1,m.2⟩,
    q,fq,fun i B => ?_⟩
  rw [← indexIdeal_positive _ _ _ _,inter_comm Z]
  change Positive (((L i).localize (· ∈ Z)).pushforward q) B ↔ B.Infinite
  rw [read i]
  exact Iff.rfl

end InfinitaryCombinatorics.MADTheory
