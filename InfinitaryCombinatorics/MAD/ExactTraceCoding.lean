import InfinitaryCombinatorics.MAD.TraceKernel
import InfinitaryCombinatorics.MAD.TraceCoding
import InfinitaryCombinatorics.MAD.TraceSelection

/-!
# An exact Cantor test for traces in a generated ideal

Finite binary supports give original members of the hitting family.
Every infinite input selects blocks meeting each of the same infinitely
many generators positively. Thus the test survives all almost disjoint
extensions over the same base ideal.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal TopologicalSpace

variable {J : SetIdeal ℕ} {A H : Set (Set ℕ)} {Z : Set ℕ}
  {V : ℕ → Set ℕ} {Φ : (ℕ → Bool) → ℕ → Bool}

/-- One sequence of blocks records every bit of every input. -/
structure TraceCode (J : SetIdeal ℕ) (A : Set (Set ℕ)) (Z : Set ℕ) (H : Set (Set ℕ))
    (V : ℕ → Set ℕ) (Φ : (ℕ → Bool) → ℕ → Bool) : Prop where
  blocks : ∀ k, (V k).Finite ∧ (V k).Nonempty ∧ V k ⊆ Z
  disjoint : Pairwise (fun k l => Disjoint (V k) (V l))
  continuous : Continuous Φ
  injective : Function.Injective Φ
  bits : ∀ b k, ∀ i ∈ V k, Φ b i = b k
  member : ∀ b : ℕ → Bool, {k | b k = true}.Finite → {i | Φ b i = true} ∈ H
  common : ∃ f : ℕ → Set ℕ, Function.Injective f ∧ (∀ i, f i ∈ A) ∧
    ∀ s : Set ℕ, s.Infinite → ∀ i, Positive J ((⋃ k ∈ s, V k) ∩ f i)

variable {C : ℕ → Set ℕ} {B : ℕ → ℕ → Set ℕ → Prop}

/-- A clopen membership test gives the required finite extension
operation inside a countable dense set of the surviving kernel. -/
theorem ADMod.traceCode_of_clopen {X : Type} [TopologicalSpace X]
    [SecondCountableTopology X] {D : X → Set ℕ}
    (ha : ADMod J A) (h : BlockPresentation J C B) (hj : Admissible J)
    (hz : Positive (generatedMod J A) Z)
    (op : ∀ i, IsClopen {x | i ∈ D x})
    (hs : ∀ x, (generatedMod J A).Small (· ∈ (D x ∩ Z : Set ℕ)))
    (hit : ∀ W ⊆ Z, Positive (generatedMod J A) W → ∃ x, Positive J (W ∩ D x)) :
    ∃ V Φ, TraceCode J A Z (range D) V Φ := by
  obtain ⟨Y,F,sub,pos,_,ne,rich⟩ := ha.exists_rich_traces h hj hz hit
  have : Nonempty F := ne.to_subtype
  obtain ⟨S,hc,dense⟩ := exists_countable_dense F
  have : Nonempty S := dense.nonempty.to_subtype
  let d (p : F) := D p.val
  have cl (i) : IsClopen {p | i ∈ d p} := (op i).preimage continuous_subtypeVal
  have small (x) : (generatedMod J A).Small (· ∈ (D x ∩ Y : Set ℕ)) :=
    (generatedMod J A).subset_small (hs x) fun _ hx => ⟨hx.1,sub hx.2⟩
  have meets (W) (inc : W ⊆ Y) := hit W (inc.trans sub)
  obtain ⟨f,inj,mem,active,thin⟩ := ha.exists_many_traces hj
    h.fsigma.positivePseudointersections pos small meets (hc.image d)
      (by rintro _ ⟨p,_,rfl⟩; exact small p.val)
  have avoid i p (hp : p ∈ S) := thin i (d p) (mem_image_of_mem d hp)
  obtain ⟨V,Φ,blocks,disj,cont,one,bits,last⟩ := exists_trace_coding
    (fun p : S => d p.val) (TraceWitness C B Y f)
    (trace_selection_step h hj rich cl dense active avoid)
  refine ⟨V,Φ,fun k => ⟨(blocks k).1,(blocks k).2.1,(blocks k).2.2.1.trans sub⟩,
    disj,cont,one,bits,?_,f,inj,mem,?_⟩
  · intro b fin
    obtain ⟨p,eq⟩ := last b fin
    exact ⟨p.val.val,eq.symm⟩
  intro s inf i sm
  obtain ⟨l,pass⟩ := (h.small _).mp sm
  obtain ⟨k,hk,late⟩ := inf.exists_gt (max i l)
  obtain ⟨n,fail⟩ := (blocks k).2.2.2 i ((le_max_left _ _).trans late.le)
  apply fail
  apply h.mono ((le_max_right _ _).trans late.le)
  exact h.down (inter_subset_inter (inter_subset_inter
    (subset_iUnion₂_of_subset k hk Subset.rfl) Subset.rfl) Subset.rfl) (pass n)

/-- The selected blocks alone lie outside every larger AD-generated
ideal whenever the input has infinite support. -/
theorem TraceCode.positive_blocks (code : TraceCode J A Z H V Φ)
    {E : Set (Set ℕ)} (sub : A ⊆ E) (he : ADMod J E)
    {s : Set ℕ} (inf : s.Infinite) :
    Positive (generatedMod J E) (⋃ k ∈ s, V k) := by
  obtain ⟨f,inj,mem,common⟩ := code.common
  intro sm
  apply (infinite_range_of_injective inj)
  apply (he.supportMod_finite sm).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨sub (mem i),common s inf i⟩

/-- The inverse image is exactly Fin, with the same map for every
almost disjoint extension of A. -/
theorem TraceCode.small_iff_finite (code : TraceCode J A Z H V Φ)
    (hs : ∀ s ∈ H, (generatedMod J A).Small (· ∈ (s ∩ Z : Set ℕ)))
    {E : Set (Set ℕ)} (sub : A ⊆ E) (he : ADMod J E) (b : ℕ → Bool) :
    (generatedMod J E).Small (· ∈ ({i | Φ b i = true} ∩ Z : Set ℕ)) ↔
      {k | b k = true}.Finite := by
  constructor
  · intro sm
    by_contra inf
    apply code.positive_blocks sub he (s := {k | b k = true}) inf
    apply (generatedMod J E).subset_small sm
    intro i hi
    obtain ⟨k,hk,hik⟩ := mem_iUnion₂.mp hi
    exact ⟨(code.bits b k i hik).trans hk,(code.blocks k).2.2 hik⟩
  intro fin
  obtain ⟨G,f,inA,small⟩ := (generatedMod_small J A _).mp (hs _ (code.member b fin))
  exact (generatedMod_small J E _).mpr ⟨G,f,inA.trans sub,small⟩

end InfinitaryCombinatorics.MADTheory
