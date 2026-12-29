import InfinitaryCombinatorics.MAD.BlockWidth

/-!
# Uniform tests on locally finite blocks

A small set passes the same level of a hereditary test on every block.
The tests may depend on the block. Local finiteness ensures that adding
a fixed finite set to every output preserves a uniform bound.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set

structure BlockPresentation (J : SetIdeal ℕ) (C : ℕ → Set ℕ)
    (B : ℕ → ℕ → Set ℕ → Prop) : Prop where
  finite : ∀ n, (C n).Finite
  locallyFinite : ∀ i, {n | i ∈ C n}.Finite
  down : ∀ {k n : ℕ} {s t : Set ℕ}, s ⊆ t → B k n t → B k n s
  mono : ∀ {k l n : ℕ} {s : Set ℕ}, k ≤ l → B k n s → B l n s
  small : ∀ s : Set ℕ, J.Small (· ∈ s) ↔ ∃ k, ∀ n, B k n (s ∩ C n)

namespace BlockPresentation

variable {J : SetIdeal ℕ} {C : ℕ → Set ℕ} {B : ℕ → ℕ → Set ℕ → Prop}
  {X : Type*}

theorem fsigma (h : BlockPresentation J C B) : FSigma J := by
  let D (k n : ℕ) := {x : ℕ → Bool | B k n ({i | x i = true} ∩ C n)}
  refine ⟨fun k => ⋂ n, D k n,fun k => isClosed_iInter fun n => ?_,?_⟩
  · exact closed_finite_test (fun x : ℕ → Bool => {i | x i = true})
      (fun i => (isOpen_discrete ({true} : Set Bool)).preimage
        (continuous_apply (A := fun _ : ℕ => Bool) i)) (h.finite n) (B := B k n) h.down
  · ext x
    simp only [mem_iUnion,mem_iInter]
    exact h.small {i | x i = true}

/-- A level works simultaneously for all the indicated outputs. -/
def Bounded (C : ℕ → Set ℕ) (B : ℕ → ℕ → Set ℕ → Prop)
    (D : X → Set ℕ) (U : Set X) (Z : Set ℕ) : Prop :=
  ∃ k, ∀ p ∈ U, ∀ n, B k n ((D p ∩ Z) ∩ C n)

variable {U V : Set X} {D : X → Set ℕ} {Y Z : Set ℕ}

theorem restrict_domain (h : BlockPresentation J C B) (hy : Y ⊆ Z)
    (b : Bounded C B D U Z) : Bounded C B D U Y := by
  obtain ⟨k,hk⟩ := b
  exact ⟨k,fun p hp n => h.down (inter_subset_inter (inter_subset_inter Subset.rfl hy) Subset.rfl) (hk p hp n)⟩

theorem restrict_parameters (sub : V ⊆ U)
    (b : Bounded C B D U Z) : Bounded C B D V Z := by
  obtain ⟨k,hk⟩ := b
  exact ⟨k,fun p hp => hk p (sub hp)⟩

theorem restrict_almost (h : BlockPresentation J C B) (hj : Admissible J) (hy : (Y \ Z).Finite)
    (b : Bounded C B D U Z) : Bounded C B D U Y := by
  obtain ⟨k,hk⟩ := b
  let I := ⋃ i ∈ Y \ Z, {n | i ∈ C n}
  have fin : I.Finite := hy.biUnion fun i _ => h.locallyFinite i
  obtain ⟨l,hl⟩ := (h.small (⋃ n ∈ I, C n)).mp
    (hj.finite_small (fin.biUnion fun n _ => h.finite n))
  refine ⟨max k l,fun p hp n => ?_⟩
  by_cases m : n ∈ I
  · apply h.mono (le_max_right k l)
    exact h.down (s := (D p ∩ Y) ∩ C n) (t := (⋃ i ∈ I, C i) ∩ C n)
      (fun _ t => ⟨mem_iUnion₂.mpr ⟨n,m,t.2⟩,t.2⟩) (hl n)
  apply h.mono (le_max_left k l)
  refine h.down (s := (D p ∩ Y) ∩ C n) (t := (D p ∩ Z) ∩ C n) (fun i t => ⟨⟨t.1.1,?_⟩,t.2⟩) (hk p hp n)
  exact Classical.byContradiction fun hn => m (mem_iUnion₂.mpr ⟨i,⟨t.1.2,hn⟩,t.2⟩)

end BlockPresentation

theorem blockWidth_presentation {C : ℕ → Set ℕ} (hc : ∀ n, (C n).Finite)
    (hl : ∀ i, {n | i ∈ C n}.Finite) :
    BlockPresentation (blockWidth C) C (fun k _ s => s.encard ≤ (k : ENat)) :=
  ⟨hc,hl,fun sub h => (encard_le_encard sub).trans h,fun le h =>
    h.trans (Nat.cast_le.mpr le),fun _ => Iff.rfl⟩

/-- Fin uses singleton blocks and a uniform bound on indices.
A bound on the size of a singleton intersection would not suffice. -/
theorem finiteSet_presentation :
    BlockPresentation (PcfProject.Ideal.finiteSet ℕ) (fun n => {n})
      (fun k _ s => s ⊆ Iic k) := by
  refine ⟨fun _ => finite_singleton _,fun i => ?_,fun a b => a.trans b,
    fun le h => h.trans (Iic_subset_Iic.mpr le),fun s => ?_⟩
  · exact (finite_singleton i).subset fun _ h => (show i = _ from h).symm
  change s.Finite ↔ _
  constructor
  · intro fin
    obtain ⟨k,hk⟩ := fin.bddAbove
    exact ⟨k,fun _ _ m => hk m.1⟩
  rintro ⟨k,hk⟩
  exact (finite_Iic k).subset fun i hi => hk i ⟨hi,rfl⟩

end InfinitaryCombinatorics.SetIdeal
