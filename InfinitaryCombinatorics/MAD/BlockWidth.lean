import InfinitaryCombinatorics.Filters.Borel
import InfinitaryCombinatorics.MAD.Katetov

/-!
# Finite block tests for Fσ ideals

The blocks may overlap. Neither disjointness nor coverage of the
underlying set is required for the bounded-width ideal.
-/

namespace InfinitaryCombinatorics
open Set

namespace SetIdeal

/-- The explicit closed-cover interface also produced by
`IsSubmeasure.fin_fsigma`. -/
def FSigma (J : SetIdeal ℕ) : Prop :=
  ∃ F : ℕ → Set (ℕ → Bool), (∀ n, IsClosed (F n)) ∧ codes J = ⋃ n, F n

/-- A hereditary test on a finite block gives a closed condition
whenever the output coordinates have open membership sets. -/
theorem closed_finite_test {X : Type*} [TopologicalSpace X]
    (d : X → Set ℕ) (op : ∀ i, IsOpen {p | i ∈ d p}) {C : Set ℕ} (fin : C.Finite)
    {B : Set ℕ → Prop} (down : ∀ {s t}, s ⊆ t → B t → B s) :
    IsClosed {p | B (d p ∩ C)} := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr fun p hp => ?_
  have h : (d p ∩ C).Finite := fin.subset inter_subset_right
  refine ⟨⋂ i ∈ d p ∩ C, {q | i ∈ d q},?_,h.isOpen_biInter fun i _ => op i,?_⟩
  · intro q hq b
    exact hp (down (s := d p ∩ C) (t := d q ∩ C) (fun i hi => ⟨mem_iInter₂.mp hq i hi,hi.2⟩) b)
  exact mem_iInter₂.mpr fun _ m => m.1

/-- A single finite bound on occupancy of all the given blocks. -/
def blockWidth (C : ℕ → Set ℕ) : SetIdeal ℕ where
  Small S := ∃ k : ℕ, ∀ n : ℕ, ({i | S i} ∩ C n).encard ≤ k
  empty_small := ⟨0,fun _ => by simp⟩
  subset_small := by
    rintro S T ⟨k,hk⟩ ht
    exact ⟨k,fun n => (encard_le_encard (inter_subset_inter
      (show {i | T i} ⊆ {i | S i} from fun i hi => ht i hi) Subset.rfl)).trans (hk n)⟩
  union_small := by
    rintro S T ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨k+l,fun n => ?_⟩
    change (({i | S i} ∪ {i | T i}) ∩ C n).encard ≤ _
    rw [union_inter_distrib_right,Nat.cast_add]
    exact (encard_union_le _ _).trans (add_le_add (hk n) (hl n))

theorem blockWidth_admissible {C : ℕ → Set ℕ} (h : (blockWidth C).IsProper) :
    Admissible (blockWidth C) := by
  refine ⟨h,fun i => ⟨1,fun n => ?_⟩⟩
  simpa using encard_le_encard
    (show {i} ∩ C n ⊆ ({i} : Set ℕ) from inter_subset_left)

theorem blockWidth_proper_iff {C : ℕ → Set ℕ} :
    (blockWidth C).IsProper ↔ ∀ k : ℕ, ∃ n, (k : ENat) < (C n).encard := by
  change (¬ ∃ k : ℕ, ∀ n, (univ ∩ C n).encard ≤ (k : ENat)) ↔ _
  simp only [univ_inter,not_exists,not_forall,not_le]

theorem blockWidth_fsigma {C : ℕ → Set ℕ} (hc : ∀ n, (C n).Finite) :
    FSigma (blockWidth C) := by
  let D (k n : ℕ) := {x : ℕ → Bool | ({i | x i = true} ∩ C n).encard ≤ k}
  refine ⟨fun k => ⋂ n, D k n,fun k => isClosed_iInter fun n => ?_,?_⟩
  · exact closed_finite_test (fun x : ℕ → Bool => {i | x i = true})
      (fun i => (isOpen_discrete ({true} : Set Bool)).preimage
        (continuous_apply (A := fun _ : ℕ => Bool) i)) (hc n)
      (B := fun s => s.encard ≤ k) (fun sub h => (encard_le_encard sub).trans h)
  · ext x
    simp only [mem_iUnion,mem_iInter]
    rfl

end SetIdeal
end InfinitaryCombinatorics
