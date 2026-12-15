import InfinitaryCombinatorics.PCF.InnerOrderAlternative

/-!
# Compactness for downward directed families of classes of site laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {J : Type*} {𝒜 : Set (Ideal I)} {𝒰 : Ideal I}
  {Q : J → I → Prop} {G : J → Set (Ideal I)}
/-- An ultrafilter retaining all the tests common to the given laws. -/
structure LawCluster (𝒜 : Set (Ideal I)) (𝒰 : Ideal I) : Prop where
  ultra : 𝒰.IsUltrafilterDual
  small : ∀ A : I → Prop, (∀ W ∈ 𝒜, W.Small A) → 𝒰.Small A

theorem LawCluster.retain (h : LawCluster 𝒜 𝒰) {E : I → Prop}
    (he : ∀ W ∈ 𝒜, W.Eventually E) : 𝒰.Eventually E :=
  h.small _ he

theorem LawCluster.enlarge (h : LawCluster 𝒜 𝒰)
    {𝒟 : Set (Ideal I)} (hd : 𝒜 ⊆ 𝒟) : LawCluster 𝒟 𝒰 :=
  ⟨h.ultra,fun A ha => h.small A (fun W hw => ha W (hd hw))⟩

theorem law_cluster_of_directed (hn : Nonempty J)
    (hu : ∀ j, ∃ W ∈ G j, W.IsUltrafilterDual)
    (hd : ∀ j r, ∃ t, G t ⊆ G j ∧ G t ⊆ G r) :
    ∃ W, ∀ j, LawCluster (G j) W := by
  let K : Ideal I := {
    Small := fun A => ∃ j, ∀ W ∈ G j, W.Small A
    empty_small := ⟨hn.some,fun W _ => W.empty_small⟩
    subset_small := by
      rintro _ _ ⟨j,hj⟩ hsub
      exact ⟨j,fun W hw => W.subset_small (hj W hw) hsub⟩
    union_small := by
      rintro _ _ ⟨j,hj⟩ ⟨r,hr⟩
      obtain ⟨t,ht,ht'⟩ := hd j r
      exact ⟨t,fun W hw => W.union_small (hj W (ht hw)) (hr W (ht' hw))⟩ }
  have hp : K.IsProper := by
    rintro ⟨j,hj⟩
    obtain ⟨W,hw,hW⟩ := hu j
    exact hW.1 (hj _ hw)
  obtain ⟨W,hW,hle⟩ := exists_ultrafilterDual_ideal_extending _ hp
  exact ⟨W,fun j => ⟨hW,fun A hA => hle A ⟨j,hA⟩⟩⟩

end InfinitaryCombinatorics.PCF
