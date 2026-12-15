import InfinitaryCombinatorics.PCF.LawCluster

/-!
# A minimal simultaneous profile for any family of tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {J : Type*} {𝒜 : Set (Ideal I)} {𝒰 : Ideal I}
  {Q : J → I → Prop} {G : J → Set (Ideal I)}
/-- Rejection of a test, expressed using the dual ideal. -/
def RejectedBy (Q : J → I → Prop) (𝒰 : Ideal I) : Set J :=
  {j | 𝒰.Small (Q j)}

/-- Choose one law, not a different maximizer for each coordinate.
No bound on the size of the set of tests is imposed. -/
theorem exists_maximal_rejection (Q : J → I → Prop) (hne : 𝒜.Nonempty)
    (hu : ∀ W ∈ 𝒜, W.IsUltrafilterDual)
    (hc : ∀ W, LawCluster 𝒜 W → W ∈ 𝒜) :
    ∃ W ∈ 𝒜, ∀ V ∈ 𝒜, RejectedBy Q W ⊆ RejectedBy Q V →
      RejectedBy Q V ⊆ RejectedBy Q W := by
  let P : Set (Set J) := {T | ∃ W ∈ 𝒜, T ⊆ RejectedBy Q W}
  have hchain : ∀ c : Set (Set J), c ⊆ P → IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ T ∈ P, ∀ t ∈ c, t ⊆ T := by
    intro c hsub htot hne'
    let G (t : c) := {W ∈ 𝒜 | t.val ⊆ RejectedBy Q W}
    have hg (t : c) : ∃ W ∈ G t, W.IsUltrafilterDual := by
      obtain ⟨W,hw,hW⟩ := hsub t.property
      exact ⟨W,⟨hw,hW⟩,hu W hw⟩
    have hd (t r : c) : ∃ a, G a ⊆ G t ∧ G a ⊆ G r := by
      rcases htot.total t.property r.property with h|h
      · exact ⟨r,fun _ hx => ⟨hx.1,h.trans hx.2⟩,Subset.rfl⟩
      · exact ⟨t,Subset.rfl,fun _ hx => ⟨hx.1,h.trans hx.2⟩⟩
    obtain ⟨t,ht⟩ := hne'
    obtain ⟨W,hW⟩ := law_cluster_of_directed ⟨⟨t,ht⟩⟩ hg hd
    have hw : W ∈ 𝒜 := hc W ((hW ⟨t,ht⟩).enlarge fun _ h' => h'.1)
    refine ⟨RejectedBy Q W,⟨W,hw,Subset.rfl⟩,?_⟩
    intro a ha j hj
    exact (hW ⟨a,ha⟩).small _ (fun _ h' => h'.2 hj)
  obtain ⟨X,hX⟩ := hne
  obtain ⟨T,_,hT⟩ := zorn_subset_nonempty P hchain ∅ ⟨X,hX,empty_subset _⟩
  obtain ⟨W,hw,hW⟩ := hT.1
  exact ⟨W,hw,fun V hv hV =>
    (hT.2 (show RejectedBy Q V ∈ P from ⟨V,hv,Subset.rfl⟩) (hW.trans hV)).trans hW⟩

end InfinitaryCombinatorics.PCF
