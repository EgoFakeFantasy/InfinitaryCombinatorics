import InfinitaryCombinatorics.MAD.FiniteNetConvergence

/-!
# Countable π-networks and indexed finite packets

Images of packets can identify different indices. One direction lifts
each chosen image back to one of its packets. For the converse, enumerate
the countably many points used by all levels and take one index per point.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Topology TopologicalSpace

/-- Each level is a countable π-network of nonempty finite sets at x.
The bound on sizes is allowed to vary from level to level. -/
def CountableFiniteNetSelection (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (F : ℕ → Set (Set X)), (∀ m, (F m).Countable) →
    (∀ m, ∃ k : ℕ, ∀ A ∈ F m, A.Nonempty ∧ A.encard ≤ k) →
    (∀ m, ∀ V ∈ 𝓝 x, ∃ A ∈ F m, A ⊆ V) →
    ∃ S : Set ℕ, S.Infinite ∧ ∃ B : ℕ → Set X, (∀ m ∈ S, B m ∈ F m) ∧
      ∀ V ∈ 𝓝 x, ∃ N, ∀ m ∈ S, N ≤ m → B m ⊆ V

variable {X : Type*} [TopologicalSpace X]

theorem CountableFiniteNetSelection.indexed (h : CountableFiniteNetSelection X) :
    BoundedFiniteNetSelection X := by
  classical
  intro u x P bound net
  let F (m : ℕ) := (fun s : Finset ℕ => u '' (s : Set ℕ)) '' P m
  have count (m) : (F m).Countable := (to_countable (P m)).image _
  have bounded (m) : ∃ k : ℕ, ∀ A ∈ F m, A.Nonempty ∧ A.encard ≤ k := by
    obtain ⟨k,hk⟩ := bound m
    refine ⟨k,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨ne,le⟩ := hk s hs
    refine ⟨(show (s : Set ℕ).Nonempty from ne).image u,(encard_image_le _ _).trans ?_⟩
    rwa [encard_coe_eq_coe_finsetCard,Nat.cast_le]
  have hits : ∀ m, ∀ V ∈ 𝓝 x, ∃ A ∈ F m, A ⊆ V := by
    intro m V hv
    obtain ⟨s,hs,sub⟩ := net m V hv
    exact ⟨_,mem_image_of_mem _ hs,image_subset_iff.mpr sub⟩
  obtain ⟨S,inf,B,mem,conv⟩ := h x F count bounded hits
  choose! p hp eq using fun m (hm : m ∈ S) =>
    (show ∃ s ∈ P m, u '' (s : Set ℕ) = B m from mem m hm)
  refine ⟨S,inf,p,hp,?_⟩
  intro V hv
  obtain ⟨N,tail⟩ := conv V hv
  refine ⟨N,fun m hm le => image_subset_iff.mp ?_⟩
  rw [eq m hm]
  exact tail m hm le

theorem BoundedFiniteNetSelection.countable (h : BoundedFiniteNetSelection X) :
    CountableFiniteNetSelection X := by
  intro x F count bound net
  choose k size using bound
  let U := ⋃ m, ⋃₀ F m
  have cnt : U.Countable := countable_iUnion fun m =>
    (count m).sUnion fun A ha => (finite_of_encard_le_coe (size m A ha).2).countable
  obtain ⟨u,cover⟩ := (cnt.insert x).exists_eq_range (insert_nonempty _ _)
  let P (m : ℕ) := {s : Finset ℕ | s.Nonempty ∧ s.card ≤ k m ∧ u '' (s : Set ℕ) ∈ F m}
  have bounded (m) : ∃ b : ℕ, ∀ s ∈ P m, s.Nonempty ∧ s.card ≤ b :=
    ⟨k m,fun _ hs => ⟨hs.1,hs.2.1⟩⟩
  have hits : ∀ m, ∀ V ∈ 𝓝 x, ∃ s ∈ P m, (s : Set ℕ) ⊆ u ⁻¹' V := by
    intro m V hv
    obtain ⟨A,ha,sub⟩ := net m V hv
    obtain ⟨ne,le⟩ := size m A ha
    have inc : A ⊆ range u := by
      rw [← cover]
      exact fun _ hy => Or.inr (mem_iUnion.mpr ⟨m,A,ha,hy⟩)
    let g := Function.invFun u
    have eq (y) (hy : y ∈ A) : u (g y) = y := Function.invFun_eq (inc hy)
    have fin := (finite_of_encard_le_coe le).image g
    have copy : u '' (fin.toFinset : Set ℕ) = A := by
      rw [fin.coe_toFinset]
      apply Subset.antisymm
      · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
        rwa [eq y hy]
      exact fun y hy => ⟨g y,mem_image_of_mem _ hy,eq y hy⟩
    have card := (encard_image_le g A).trans le
    rw [fin.encard_eq_coe_toFinset_card,Nat.cast_le] at card
    refine ⟨fin.toFinset,⟨?_,card,by rwa [copy]⟩,image_subset_iff.mp (copy.subset.trans sub)⟩
    change (fin.toFinset : Set ℕ).Nonempty
    rw [fin.coe_toFinset]
    exact ne.image g
  obtain ⟨S,inf,p,mem,conv⟩ := h u x P bounded hits
  refine ⟨S,inf,fun m => u '' (p m : Set ℕ),fun m hm => (mem m hm).2.2,?_⟩
  intro V hv
  obtain ⟨N,tail⟩ := conv V hv
  exact ⟨N,fun m hm le => image_subset_iff.mpr (tail m hm le)⟩

theorem countableFiniteNetSelection_iff :
    CountableFiniteNetSelection X ↔ BoundedFiniteNetSelection X :=
  ⟨CountableFiniteNetSelection.indexed,BoundedFiniteNetSelection.countable⟩

theorem boundedFiniteNetSelection_of_firstCountable [FirstCountableTopology X] :
    BoundedFiniteNetSelection X := by
  intro u x P _ net
  obtain ⟨D,basis⟩ := isCountablyGenerated_iff_exists_antitone_basis.mp
    (inferInstance : (𝓝 x).IsCountablyGenerated)
  choose p mem sub using fun m => net m (D m) (basis.mem m)
  refine ⟨univ,infinite_univ,p,fun m _ => mem m,?_⟩
  intro V hv
  obtain ⟨N,inc⟩ := basis.mem_iff.mp hv
  exact ⟨N,fun m _ le => (sub m).trans (preimage_mono ((basis.antitone le).trans inc))⟩

end InfinitaryCombinatorics.MADTheory
