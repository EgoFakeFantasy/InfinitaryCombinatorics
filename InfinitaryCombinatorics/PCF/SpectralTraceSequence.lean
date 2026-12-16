import InfinitaryCombinatorics.PCF.SpectralDiagonalSystem

/-!
# Following a changing test on the original coordinates

No selectivity is needed. At step n retain the finite intersection
of the tests chosen at the preceding coordinates.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- Every test along the sequence contains the actual strict tail. -/
theorem spectral_trace_sequence {U : Ideal I} (hu : U.IsUltrafilterDual)
    (hs : U.Eventually (· ∈ S)) (F : I → Set I) (hf : ∀ i ∈ S, U.Eventually (· ∈ (F i))) :
    ∃ e : ℕ → I, range e ⊆ S ∧ ∀ m n, m < n → e n ∈ F (e m) := by
  classical
  let W := {T : Set I // T ⊆ S ∧ U.Eventually (· ∈ T)}
  have pos (T : W) : T.val.Nonempty := by
    by_contra empty
    exact hu.1.not_eventually_of_forall_not (fun i hi => empty ⟨i,hi⟩) T.property.2
  choose c mem using pos
  let step (T : W) : W := ⟨T.val ∩ F (c T),inter_subset_left.trans T.property.1,
    U.eventually_and T.property.2 (hf _ (T.property.1 (mem T)))⟩
  let D : ℕ → W := Nat.rec ⟨S,Subset.rfl,hs⟩ (fun _ T => step T)
  have sub : Antitone fun n => (D n).val :=
    antitone_nat_of_succ_le (fun _ => inter_subset_left)
  refine ⟨fun n => c (D n),range_subset_iff.mpr (fun n => (D n).property.1 (mem _)),?_⟩
  intro m n lt
  have h : c (D n) ∈ (D (m+1)).val := sub (Nat.succ_le_of_lt lt) (mem _)
  exact (show c (D n) ∈ (D m).val ∩ F (c (D m)) from h).2

/-- Nonprincipal concentration on the range forces every one
of the tests to be large. The map need not be injective. -/
theorem spectral_trace_large {U : Ideal I} (hu : U.IsUltrafilterDual)
    {e : ℕ → I} {F : I → Set I} (tail : ∀ m n, m < n → e n ∈ F (e m))
    (np : ∀ i, U ≠ Ideal.excludePoint i) (pos : ¬ U.Small (· ∈ (range e)))
    (i : I) (hi : i ∈ range e) : ¬ U.Small (· ∈ (F i)) := by
  classical
  obtain ⟨m,rfl⟩ := hi
  intro sm
  apply pos
  apply U.subset_small (U.union_small sm (hu.finset_small_of_forall_ne_excludePoint
    np ((Finset.range (m+1)).image e)))
  rintro _ ⟨n,rfl⟩
  rcases lt_or_ge m n with h|h
  · exact Or.inl (tail m n h)
  exact Or.inr (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le h),rfl⟩)

end InfinitaryCombinatorics.PCF
