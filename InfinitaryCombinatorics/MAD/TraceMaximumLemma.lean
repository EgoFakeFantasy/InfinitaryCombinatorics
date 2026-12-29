import InfinitaryCombinatorics.MAD.ChainPIdeal
import InfinitaryCombinatorics.MAD.ModuloPMap

/-!
# A maximum for small traces

A pseudounion of countably many K-small generators puts all of them
into one finite support. Under the compatibility dichotomy, their
union therefore gives a maximum modulo J for all K-small traces on T.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

variable {J K : SetIdeal ℕ} {A : Set (Set ℕ)} {T : Set ℕ}

/-- Finiteness of the small generators needs only their containment in T,
without the dichotomy for the remaining generators. -/
theorem ADMod.finite_small_of_small_traces (ha : ADMod J A) (hj : Admissible J)
    (hp : PIdeal K) (sub : ∀ a ∈ A, a ⊆ T)
    (small : ∀ s : Set ℕ, K.Small (· ∈ s) → (generatedMod J A).Small (· ∈ (s ∩ T : Set ℕ))) :
    {a ∈ A | K.Small (· ∈ a)}.Finite := by
  let F := {a ∈ A | K.Small (· ∈ a)}
  by_contra inf
  have hi : F.Infinite := inf
  let e := hi.natEmbedding F
  obtain ⟨s,hs,almost⟩ := hp (fun n => (e n).val) (fun n => (e n).property.2)
  have inj : Function.Injective (fun n => (e n).val) :=
    Subtype.val_injective.comp e.injective
  apply infinite_range_of_injective inj
  apply (ha.supportMod_finite (small s hs)).subset
  rintro _ ⟨n,rfl⟩
  have mem : (e n).val ∈ A := (e n).property.1
  refine ⟨mem,fun miss => ha.1 _ mem ?_⟩
  apply J.subset_small (J.union_small (hj.finite_small (almost n)) miss)
  intro x hx
  by_cases h : x ∈ s
  · exact Or.inr ⟨⟨h,sub _ mem hx⟩,hx⟩
  exact Or.inl ⟨hx,h⟩

private theorem small_sUnion_of_finite {F : Set (Set ℕ)} (fin : F.Finite)
    (small : ∀ a ∈ F, K.Small (· ∈ a)) : K.Small (· ∈ (⋃₀ F : Set ℕ)) := by
  induction F,fin using Set.Finite.induction_on with
  | empty =>
    rw [sUnion_empty]
    exact K.empty_small
  | @insert a F _ _ ih =>
    rw [sUnion_insert]
    exact K.union_small (small a (mem_insert _ _)) (ih fun b hb => small b (Or.inr hb))

/-- The K-small generators cover every K-small trace modulo J. The trace
is active precisely when there is at least one such generator. -/
theorem ADMod.maximum_of_small_traces (ha : ADMod J A) (hj : Admissible J)
    (hp : PIdeal K)
    (compat : ∀ a ∈ A, a ⊆ T ∧
      (K.Small (· ∈ a) ∨ ∀ s : Set ℕ, K.Small (· ∈ s) → (a ∩ s).Finite))
    (small : ∀ s : Set ℕ, K.Small (· ∈ s) → (generatedMod J A).Small (· ∈ (s ∩ T : Set ℕ))) :
    HasTraceMaximum K J T ∧ (TraceActive K J T ↔ ∃ a ∈ A, K.Small (· ∈ a)) := by
  let F := {a ∈ A | K.Small (· ∈ a)}
  have fin : F.Finite := ha.finite_small_of_small_traces hj hp (fun a m => (compat a m).1) small
  have sub : F ⊆ A := fun _ m => m.1
  have bound (s : Set ℕ) (hs : K.Small (· ∈ s)) : AlmostIncluded J (s ∩ T) (⋃₀ F) := by
    apply (ha.supportMod_subset_iff (small s hs) fin sub).mp
    intro a hit
    refine ⟨hit.1,(compat a hit.1).2.resolve_right (fun orth => hit.2 ?_)⟩
    exact hj.finite_small ((orth s hs).subset fun _ m => ⟨m.2,m.1.1⟩)
  refine ⟨⟨⋃₀ F,?_,small_sUnion_of_finite fin (fun _ m => m.2),bound⟩,?_,?_⟩
  · rintro x ⟨a,ma,hx⟩
    exact (compat a ma.1).1 hx
  · rintro ⟨s,hs,pos⟩
    by_contra none
    apply pos
    apply J.subset_small (bound s hs)
    intro x hx
    refine ⟨hx,?_⟩
    rintro ⟨a,ma,_⟩
    exact none ⟨a,ma.1,ma.2⟩
  · rintro ⟨a,ma,hs⟩
    refine ⟨a,hs,fun miss => ha.1 a ma ?_⟩
    exact J.subset_small miss fun _ m => ⟨m,(compat a ma).1 m⟩

end InfinitaryCombinatorics.MADTheory
