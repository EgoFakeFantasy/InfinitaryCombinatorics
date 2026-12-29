import InfinitaryCombinatorics.MAD.FiniteNetImages
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Countable finite-set π-networks without size bounds

A single convergent selection suffices to diagonalize countably many
networks. Tag the packets in level m by a point z m distinct from the
limit. Since the tags converge, the tagged family is still a π-network.
Convergence of a selection forces its levels to tend to infinity.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Topology TopologicalSpace

/-- The Fréchet–Urysohn property for countable π-networks of finite sets. -/
def CountableFUFin (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (F : Set (Set X)), F.Countable →
    (∀ A ∈ F, A.Nonempty ∧ A.Finite) →
    (∀ V ∈ 𝓝 x, ∃ A ∈ F, A ⊆ V) →
    ∃ B : ℕ → Set X, (∀ n, B n ∈ F) ∧ ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, B n ⊆ V

variable {X : Type*} [TopologicalSpace X]

theorem countableFUFin_of_firstCountable [FirstCountableTopology X] : CountableFUFin X := by
  intro x F _ _ net
  obtain ⟨D,basis⟩ := isCountablyGenerated_iff_exists_antitone_basis.mp
    (inferInstance : (𝓝 x).IsCountablyGenerated)
  choose B mem sub using fun m => net (D m) (basis.mem m)
  refine ⟨B,mem,fun V hv => ?_⟩
  obtain ⟨N,inc⟩ := basis.mem_iff.mp hv
  exact (eventually_ge_atTop N).mono fun m ge => (sub m).trans ((basis.antitone ge).trans inc)

private theorem CountableFUFin.tags (h : CountableFUFin X) {x : X} {u : ℕ → X}
    (near : ∀ V ∈ 𝓝 x, ∃ i, u i ≠ x ∧ u i ∈ V) :
    ∃ z : ℕ → X, (∀ n, z n ≠ x) ∧ Tendsto z atTop (𝓝 x) := by
  let F := (fun i => ({u i} : Set X)) '' {i | u i ≠ x}
  have valid : ∀ A ∈ F, A.Nonempty ∧ A.Finite := by
    rintro _ ⟨i,_,rfl⟩
    exact ⟨singleton_nonempty _,finite_singleton _⟩
  have net : ∀ V ∈ 𝓝 x, ∃ A ∈ F, A ⊆ V := by
    intro V hv
    obtain ⟨i,ne,mem⟩ := near V hv
    exact ⟨{u i},⟨i,ne,rfl⟩,singleton_subset_iff.mpr mem⟩
  obtain ⟨B,mem,conv⟩ := h x F ((to_countable _).image _) valid net
  choose a diff eq using fun n =>
    (show ∃ i, u i ≠ x ∧ ({u i} : Set X) = B n from mem n)
  refine ⟨fun n => u (a n),diff,tendsto_def.mpr fun V hv => ?_⟩
  exact (conv V hv).mono fun n sub => sub (by rw [← eq n]; exact mem_singleton _)

/-- The packets can have arbitrary finite sizes within each level, and
their images can identify distinct indices. Even empty packets are allowed. -/
theorem CountableFUFin.diagonal [T1Space X] (h : CountableFUFin X)
    (u : ℕ → X) (x : X) (P : ℕ → Set (Finset ℕ))
    (net : ∀ m, ∀ V ∈ 𝓝 x, ∃ s ∈ P m, (s : Set ℕ) ⊆ u ⁻¹' V) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ p : ℕ → Finset ℕ,
      (∀ n, p n ∈ P (m n)) ∧ ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, (p n : Set ℕ) ⊆ u ⁻¹' V := by
  by_cases near : ∀ V ∈ 𝓝 x, ∃ i, u i ≠ x ∧ u i ∈ V
  · obtain ⟨z,ne,tend⟩ := h.tags near
    let tag (m : ℕ) (s : Finset ℕ) := insert (z m) (u '' (s : Set ℕ))
    let F := ⋃ m, tag m '' P m
    have cnt : F.Countable := countable_iUnion fun m => (to_countable (P m)).image _
    have valid : ∀ A ∈ F, A.Nonempty ∧ A.Finite := by
      intro A ha
      obtain ⟨m,s,_,rfl⟩ := mem_iUnion.mp ha
      exact ⟨insert_nonempty _ _,(s.finite_toSet.image u).insert _⟩
    have hits : ∀ V ∈ 𝓝 x, ∃ A ∈ F, A ⊆ V := by
      intro V hv
      obtain ⟨m,hm⟩ := (tend.eventually_mem hv).exists
      obtain ⟨s,hs,sub⟩ := net m V hv
      exact ⟨tag m s,mem_iUnion.mpr ⟨m,mem_image_of_mem _ hs⟩,
        insert_subset hm (image_subset_iff.mpr sub)⟩
    obtain ⟨B,mem,conv⟩ := h x F cnt valid hits
    choose m p hp eq using fun n =>
      (show ∃ m, ∃ s ∈ P m, tag m s = B n from mem_iUnion.mp (mem n))
    have late : Tendsto m atTop atTop := by
      refine tendsto_atTop.2 fun k => ?_
      have nh : (z '' Iio k)ᶜ ∈ 𝓝 x :=
        ((finite_Iio k).image z).isClosed.isOpen_compl.mem_nhds
          (fun ⟨j,_,e⟩ => ne j e)
      apply (conv _ nh).mono
      intro n sub
      rw [← eq n] at sub
      exact le_of_not_gt fun lt => sub (mem_insert _ _) (mem_image_of_mem z lt)
    obtain ⟨e,mono,strict⟩ := strictMono_subseq_of_tendsto_atTop late
    refine ⟨m ∘ e,strict,p ∘ e,fun n => hp (e n),fun V hv => ?_⟩
    apply (mono.tendsto_atTop.eventually (conv V hv)).mono
    intro n sub
    change B (e n) ⊆ V at sub
    rw [← eq (e n)] at sub
    exact image_subset_iff.mp (show u '' (p (e n) : Set ℕ) ⊆ V from
      fun _ mem' => sub (Or.inr mem'))
  · obtain ⟨V,notHit⟩ := not_forall.mp near
    obtain ⟨hv,only⟩ := Classical.not_imp.mp notHit
    choose p mem sub using fun n => net n V hv
    refine ⟨id,strictMono_id,p,mem,fun W hw => Eventually.of_forall fun n j hj => ?_⟩
    have eq : u j = x := of_not_not fun ne => only ⟨j,ne,sub n hj⟩
    change u j ∈ W
    rw [eq]
    exact mem_of_mem_nhds hw

end InfinitaryCombinatorics.MADTheory
