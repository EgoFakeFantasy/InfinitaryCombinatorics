import InfinitaryCombinatorics.MAD.PsiCellFamily

/-!
# Almost-normality of Ψ-spaces

Corral Rojas–Rodrigues–Ronchim, Proposition 2.5 and Theorem E.
The topology is the original Ψ topology, and only the first of the
two closed sets is required to be regular closed.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace

open Set Cardinal MADTheory MADTheory.PsiRepair

variable {A : Set (Set ℕ)} {S T : Set (PsiSpace A)}

def AlmostNormal (A : Set (Set ℕ)) : Prop :=
  ∀ S T : Set (PsiSpace A), S = closure (interior S) → IsClosed T → Disjoint S T →
    ∃ U V, IsOpen U ∧ IsOpen V ∧ S ⊆ U ∧ T ⊆ V ∧ Disjoint U V

def selected (A : Set (Set ℕ)) (C : Set ℕ) : Set A := {a | (C ∩ a.val).Infinite}

/-- Nat points already determine a regular closed set. -/
theorem regularClosed_iff_nat_closure (ha : ∀ a ∈ A, a.Infinite) :
    S = closure (interior S) ↔ ∃ C : Set ℕ, S = closure (nat '' C) := by
  constructor
  · intro h
    have hs : IsClosed S := by rw [h]; exact isClosed_closure
    refine ⟨nat ⁻¹' S,Subset.antisymm ?_ (closure_minimal (image_preimage_subset _ _) hs)⟩
    have sub : interior S ⊆ closure (nat '' (nat ⁻¹' S)) := by
      rintro (n|a) m
      · exact subset_closure (mem_image_of_mem _ (show n ∈ nat ⁻¹' S from
          (show nat n ∈ S from interior_subset m)))
      apply (point_mem_closure_iff (s := nat ⁻¹' S) a).2
      have oi : IsOpen (interior S) := isOpen_interior
      apply ((ha _ a.property).diff (oi a m)).mono
      intro n hn
      have m' : nat n ∈ interior S := not_not.mp fun bad => hn.2 ⟨hn.1,bad⟩
      exact ⟨(show nat n ∈ S from interior_subset m'),hn.1⟩
    exact Set.Subset.trans (le_of_eq h) (closure_minimal sub isClosed_closure)
  · rintro ⟨C,rfl⟩
    have ho : IsOpen (nat '' C : Set (PsiSpace A)) := by
      rintro a ⟨n,_,eq⟩
      cases eq
    exact Subset.antisymm (closure_mono (interior_maximal subset_closure ho))
      (closure_minimal interior_subset isClosed_closure)

theorem clopen_between_partitioned (hs : IsClosed S) (ht : IsClosed T) (hd : Disjoint S T)
    {D : Set ℕ} (hD : Partitions (point ⁻¹' S) D) :
    ∃ U, IsClopen U ∧ S ⊆ U ∧ T ⊆ Uᶜ := by
  let E := (D ∪ nat ⁻¹' S) \ (nat ⁻¹' T)
  refine ⟨region (point ⁻¹' S) E,region_clopen_iff.mpr ⟨?_,?_⟩,?_,?_⟩
  · intro a ha
    have hf := ht.isOpen_compl a (Set.disjoint_left.mp hd ha)
    apply ((hD.1 a ha).union hf).subset
    rintro n ⟨hn,he⟩
    by_cases m : n ∈ D
    · exact Or.inr ⟨hn,fun hn' => he ⟨Or.inl m,hn'⟩⟩
    · exact Or.inl ⟨hn,m⟩
  · intro a ha
    have hf := hs.isOpen_compl a ha
    apply ((hD.2 a ha).union hf).subset
    rintro n ⟨hn,(m|m),_⟩
    · exact Or.inl ⟨hn,m⟩
    · exact Or.inr ⟨hn,fun hn' => hn' m⟩
  · rintro (n|a) h
    · exact ⟨Or.inr h,Set.disjoint_left.mp hd h⟩
    · exact h
  · rintro (n|a) h he
    · exact he.2 h
    · exact Set.disjoint_left.mp hd he h

theorem almostNormal_iff (ha : ∀ a ∈ A, a.Infinite) :
    AlmostNormal A ↔ ∀ C : Set ℕ, ∃ D, Partitions (selected A C) D := by
  constructor
  · intro h C
    let S : Set (PsiSpace A) := closure (nat '' C)
    let B := selected A C
    have hd : Disjoint S (point '' Bᶜ) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ hs ⟨a,ha,rfl⟩
      exact ha ((point_mem_closure_iff a).mp hs)
    obtain ⟨U,V,hu,hv,hs,ht,hdis⟩ := h _ _ ((regularClosed_iff_nat_closure ha).mpr ⟨C,rfl⟩)
      (isClosed_image_point Bᶜ) hd
    refine ⟨nat ⁻¹' U,fun a m => hu a (hs ((point_mem_closure_iff a).mpr m)),fun a m => ?_⟩
    exact (hv a (ht (mem_image_of_mem _ m))).subset
      (fun _ hx => ⟨hx.1,Set.disjoint_left.mp hdis hx.2⟩)
  · intro h S T hs ht hd
    obtain ⟨C,rfl⟩ := (regularClosed_iff_nat_closure ha).mp hs
    obtain ⟨D,sep⟩ := h C
    have eq : selected A C = point ⁻¹' (closure (nat '' C) : Set (PsiSpace A)) :=
      Set.ext fun a => (point_mem_closure_iff a).symm
    rw [eq] at sep
    obtain ⟨U,hU,hS,hT⟩ := clopen_between_partitioned isClosed_closure ht hd sep
    exact ⟨U,Uᶜ,hU.2,hU.1.isOpen_compl,hS,hT,disjoint_compl_right⟩

/-- The repaired recursion applies to any countably infinite AD seed. -/
theorem almostNormal_extension_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (ha : R0.AlmostDisjoint A)
    (hc : A.Countable) :
    ∃ B, A ⊆ B ∧ MAD B ∧ AlmostNormal B ∧ ¬ NormalSpace (PsiSpace B) := by
  obtain ⟨B,sub,hm,tests⟩ := separators_ch ch ha hc
  refine ⟨B,sub,hm,(almostNormal_iff hm.1.2.1).mpr ?_,not_normal_of_mad hm⟩
  intro C
  obtain ⟨D,_,steps⟩ := tests C
  refine ⟨D,fun a m => (steps _ a.property).1 m,fun a m => ?_⟩
  exact ((steps _ a.property).2 (not_infinite.mp m)).subset fun _ h => ⟨h.2,h.1⟩

/-- Theorem E, with non-normality of the very same space. -/
theorem exists_almostNormal_mad_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A, MAD A ∧ AlmostNormal A ∧ ¬ NormalSpace (PsiSpace A) := by
  obtain ⟨_,ha,hc⟩ := countable_seed
  obtain ⟨B,_,h⟩ := almostNormal_extension_ch ch ha hc
  exact ⟨B,h⟩

end InfinitaryCombinatorics.TBE.PsiSpace
