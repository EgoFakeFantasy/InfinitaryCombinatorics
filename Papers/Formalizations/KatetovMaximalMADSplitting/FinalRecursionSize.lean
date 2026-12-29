import Formalizations.KatetovMaximalMADSplitting.FinalRecursionTrim
namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal
noncomputable section
variable {E : SIndex → Set ℕ} {addOk : Stage E → Stage E → Prop}
variable (S : StepInterface E addOk) (B : RecursionBudget E addOk)

def codedSet (z : Set ℕ) : Set ℕ :=
  (⋃ n : ℕ, initialSeed (2*n)) ∪ ⋃ n ∈ z, initialSeed (2*n+1)

theorem codedSet_pos (z : Set ℕ) : ¬InIdeal (F S B) (codedSet z) := by
  rintro ⟨V,hV,hVF,hsub⟩
  let e : ℕ → Set ℕ := fun n => ReducedImage (finalStage S B).M 1 1 (initialSeed (2*n))
  have he : Function.Injective e := by
    intro n m h
    have h' := final_identity_injective S B h
    omega
  have hInf := infinite_range_of_injective he
  obtain ⟨a,ha,hn⟩ := (hInf.diff hV).nonempty
  obtain ⟨n,rfl⟩ := ha
  have haF : e n ∈ F S B := final_identity_seed S B _
  have haInf := (final_ad S B).1 _ haF
  have haSub : AlmostSubset (e n) (codedSet z) :=
    (identityReducedImage_equiv (finalStage S B).M (initialSeed (2*n))).1.trans
      (almostSubset_of_subset (fun x hx => Or.inl (mem_iUnion.mpr ⟨n,hx⟩)))
  have hcov := haSub.trans hsub
  have hbad : (⋃ b ∈ V, e n ∩ b).Finite := hV.biUnion (fun b hb =>
    (final_ad S B).2 _ haF _ (hVF hb) (fun heq => hn (heq ▸ hb)))
  apply haInf ((hcov.union hbad).subset ?_)
  intro x hx
  by_cases h : x ∈ ⋃ b ∈ V,b
  · obtain ⟨b,hb,hxb⟩ := mem_iUnion₂.mp h
    exact Or.inr (mem_iUnion₂.mpr ⟨b,hb,hx,hxb⟩)
  · exact Or.inl ⟨hx,h⟩

theorem codedSet_injective : Function.Injective codedSet := by
  intro z w h
  ext n
  have hp : Nat.pair (2*n+1) 0 ∈ initialSeed (2*n+1) := mem_range_self _
  have hm (t : Set ℕ) : Nat.pair (2*n+1) 0 ∈ codedSet t ↔ n ∈ t := by
    constructor
    · rintro (he|ho)
      · obtain ⟨m,hm⟩ := mem_iUnion.mp he
        exact False.elim ((disjoint_left.mp (initialSeed_disjoint (show 2*n+1 ≠ 2*m by omega))) hp hm)
      · obtain ⟨m,hm,hmp⟩ := mem_iUnion₂.mp ho
        by_cases hmn : n=m
        · simpa [hmn] using hm
        · exact False.elim ((disjoint_left.mp (initialSeed_disjoint (show 2*n+1 ≠ 2*m+1 by omega))) hp hmp)
    · intro ht
      exact Or.inr (mem_iUnion₂.mpr ⟨n,ht,hp⟩)
  rw [← hm z,← hm w,h]

def positiveCode (z : Set ℕ) : Pos S B := ⟨codedSet z,codedSet_pos S B z⟩

theorem positiveCode_injective : Function.Injective (positiveCode S B) :=
  fun _ _ h => codedSet_injective (congrArg Subtype.val h)

theorem trimmed_card : #(trimmedFamily S B) = 𝔠 := by
  apply le_antisymm
  · exact (mk_le_of_injective (Subtype.val_injective (p := fun a => a ∈ trimmedFamily S B))).trans_eq
      (by rw [Cardinal.mk_set,Cardinal.mk_nat,Cardinal.two_power_aleph0])
  · let f : Set ℕ → trimmedFamily S B := fun z =>
      ⟨trimmedRep S B ⟨chosenActor S B (positiveCode S B z),chosenActor_mem S B _⟩,mem_range_self _⟩
    have hf : Function.Injective f := by
      intro z w h
      apply positiveCode_injective S B
      apply chosenActor_injective S B
      exact congrArg Subtype.val (trimmedRep_injective S B (congrArg Subtype.val h))
    have hc := mk_le_of_injective hf
    rw [Cardinal.mk_set,Cardinal.mk_nat,Cardinal.two_power_aleph0] at hc
    exact hc

include S B in
theorem continuum_recursion_endpoint :
    ∃ A : Set (Set ℕ), #A = 𝔠 ∧ CompletelySeparable A ∧ WeaklyTight A ∧
      KatetovUniform A ∧ KatetovMaximal A :=
  ⟨trimmedFamily S B,trimmed_card S B,trimmed_cs S B,trimmed_weaklyTight S B,
    trimmed_uniform S B,trimmed_maximal S B⟩

end
end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
