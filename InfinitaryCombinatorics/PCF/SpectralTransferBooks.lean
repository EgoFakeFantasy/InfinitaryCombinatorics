import InfinitaryCombinatorics.PCF.SpectralAtomSystem

/-!
# Finite unions of partial transfer tables

In each row we pick only one table. To control the total cost
we use both expansion estimates on the same threshold test.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

/-- Restrict a table to any subfamily. -/
theorem TransferBook.mono (book : TransferBook a Λ) {D : Set Cardinal.{u}}
    (sub : D ⊆ Λ) : TransferBook a D := by
  obtain ⟨ok,B,hB,tr⟩ := book
  let j (x : D) : Λ := ⟨x.val,sub x.property⟩
  refine ⟨fun ν h => ok ν (sub h),B ∘ j,fun x => hB (j x),?_⟩
  intro U f
  exact tr U (j ∘ f)

/-- Independent choices can be joined for two subfamilies. -/
theorem TransferBook.union (book : TransferBook a Λ) {D : Set Cardinal.{u}}
    (other : TransferBook a D)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) : TransferBook a (Λ ∪ D) := by
  classical
  obtain ⟨ok,A,hA,ta⟩ := book
  obtain ⟨ok',B,hB,tb⟩ := other
  let Z := ↥(Λ ∪ D)
  have both (ν) (h : ν ∈ Λ ∪ D) := Or.elim h (ok ν) (ok' ν)
  have rows (z : Z) : ∃ S, Generates a z.val S ∧
      ((∃ x : Λ, x.val = z.val ∧ S = A x) ∨ ∃ y : D, y.val = z.val ∧ S = B y) := by
    rcases z.property with h|h
    · exact ⟨_,hA ⟨z.val,h⟩,Or.inl ⟨⟨_,h⟩,rfl,rfl⟩⟩
    exact ⟨_,hB ⟨z.val,h⟩,Or.inr ⟨⟨_,h⟩,rfl,rfl⟩⟩
  choose R hR choice using rows
  refine ⟨both,R,hR,SpectralExpansionBound.transfer ?_ hr hp (fun z => both _ z.property)⟩
  intro ν hn
  obtain ⟨T,ht⟩ := progressive_generator hr hp hn
  refine ⟨T,ht,(belowIdeal a _).subset_small ((belowIdeal a _).union_small
    (ta.expansion_small hr hp ht.small) (tb.expansion_small hr hp ht.small)) ?_⟩
  rintro i ⟨z,hz,hi⟩
  rcases choice z with ⟨x,e,h⟩|⟨y,e,h⟩
  · exact Or.inl ⟨x,e.symm ▸ hz,show i ∈ A x from h ▸ hi⟩
  exact Or.inr ⟨y,e.symm ▸ hz,h ▸ hi⟩

/-- Take the stable hull only after putting all the partial tables together. -/
theorem TransferBook.system (book : TransferBook a {ν | Possible a ν})
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) : HasSpectralSystem a := by
  obtain ⟨_,A,hA,ta⟩ := book
  have bound : SpectralExpansionBound a Subtype.val A := by
    intro ν h
    obtain ⟨T,ht⟩ := progressive_generator hr hp h
    exact ⟨T,ht,ta.expansion_small hr hp ht.small⟩
  exact ⟨_,bound.system hr hp (fun ν h => ⟨⟨ν,h⟩,rfl⟩) hA⟩

end InfinitaryCombinatorics.PCF
