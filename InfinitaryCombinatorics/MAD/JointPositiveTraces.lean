import InfinitaryCombinatorics.MAD.JointPacketChoice
import InfinitaryCombinatorics.MAD.CommonPositiveTrace

/-!
# Simultaneous positive inverse images below 𝔭

Different tests may have different domains, maps, base ideals and
adjoined families. Even a constant map is allowed. The finite packets
are pushed forward only after thinning on the original domain.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants

variable {I R : Type} {J : I → SetIdeal ℕ} {A : I → Set (Set ℕ)}
    {Y : I → Set ℕ} {p : I → ℕ → ℕ} {X : Set ℕ} {T : R → Set ℕ}

/-- A fixed domain X is retained literally. No bound on the fibres
of the maps or on the sizes of the old families is needed. -/
theorem joint_positive_traces (si : #I < pseudoIntersectionNumber)
    (sr : #R < pseudoIntersectionNumber) (ad : ∀ i, Admissible (J i))
    (fs : ∀ i, FSigma (J i)) (ha : ∀ i, ADMod (J i) (A i))
    (center : ∀ i, ∀ s : Set R, s.Finite → Positive (generatedMod (J i) (A i))
      (Y i ∩ p i ⁻¹' {k ∈ X | ∀ r ∈ s, k ∈ T r})) :
    ∃ Z ⊆ X, (∀ r, AlmostSubset Z (T r)) ∧
      ∀ i, Positive (generatedMod (J i) (A i)) (Y i ∩ p i ⁻¹' Z) := by
  let K (i) := generatedMod (J i) (A i)
  suffices ans : ∃ Z ⊆ X, (∀ r, AlmostSubset Z (T r)) ∧
      ∀ i, Positive (indexIdeal (K i) (p i) (Y i)) Z by
    obtain ⟨Z,sub,below,pos⟩ := ans
    exact ⟨Z,sub,below,fun i => (indexIdeal_positive _ _ _ _).mp (pos i)⟩
  apply joint_packet_choice si sr
  intro i
  have good (s : Set R) (fin : s.Finite) : Positive (K i)
      {k ∈ Y i ∩ p i ⁻¹' X | ∀ r ∈ s, k ∈ p i ⁻¹' T r} :=
    fun sm => center i s fin ((K i).subset_small sm fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
  obtain ⟨U,sub,pos,below⟩ := (ha i).positive_pseudo_of_lt_p (ad i) (fs i) sr
    (fun r => p i ⁻¹' T r) good
  obtain ⟨P,spec,live⟩ := (ha i).diagonal_packets (ad i) (fs i)
    (D := fun _ => U) antitone_const (fun _ => pos)
  refine ⟨fun n => p i '' P n,fun n => ⟨(spec n).1.image _,?_⟩,?_,?_⟩
  · rintro _ ⟨k,hk,rfl⟩
    exact (sub ((spec n).2 hk).1).2
  · intro r
    obtain ⟨m,bd⟩ := (below r).bddAbove
    refine ⟨m+1,fun n hn => ?_⟩
    rintro _ ⟨k,hk,rfl⟩
    obtain ⟨mem,lo⟩ := (spec n).2 hk
    exact of_not_not fun out => (hn.trans (mem_Ici.mp lo)).not_gt
      (Nat.lt_succ_of_le (bd ⟨mem,out⟩))
  · intro S inf
    apply (indexIdeal_positive _ _ _ _).mpr
    intro sm
    apply live S inf
    apply (K i).subset_small sm
    intro k hk
    obtain ⟨n,m,t⟩ := mem_iUnion₂.mp hk
    exact ⟨(sub ((spec n).2 t).1).1,mem_iUnion₂.mpr ⟨n,m,mem_image_of_mem _ t⟩⟩

end InfinitaryCombinatorics.MADTheory
