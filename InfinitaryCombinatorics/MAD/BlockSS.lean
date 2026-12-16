import Mathlib.Data.Nat.Nth
import InfinitaryCombinatorics.MAD.ShelahSteprans

/-!
# Single and simultaneous block Shelah–Steprāns tests

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Definition 60,
the implications there and the observation preceding Corollary 62.
The rows are nonempty, finite and in their original strict order.
The countable version uses **one** old small set for every test.
-/

namespace InfinitaryCombinatorics.MADTheory

open Set SetIdeal

variable {A : Set (Set ℕ)} {b : ℕ → Set ℕ}

structure BlockSeq (b : ℕ → Set ℕ) : Prop where
  fin : ∀ i, (b i).Finite
  live : ∀ i, (b i).Nonempty
  sep : ∀ ⦃i j : ℕ⦄, i < j → ∀ x ∈ b i, ∀ y ∈ b j, x < y

/-- The containment form of the first test. -/
def BlockSS (A : Set (Set ℕ)) : Prop :=
  ∀ b : ℕ → Set ℕ, BlockSeq b → FinPositive (generatedIdeal A) (range b) →
    ∃ c, InIdeal A c ∧ {i | b i ⊆ c}.Infinite

def OmegaBlockSS (A : Set (Set ℕ)) : Prop :=
  ∀ B : ℕ → ℕ → Set ℕ, (∀ i, BlockSeq (B i)) →
    (∀ i, FinPositive (generatedIdeal A) (range (B i))) →
    ∃ c, InIdeal A c ∧ ∀ i, {n | B i n ⊆ c}.Infinite

/-- No infinite subunion belongs to the ideal. Positivity of the test
is expressed separately: the width obstruction does not require it. -/
def NoCapture (A : Set (Set ℕ)) (b : ℕ → Set ℕ) : Prop :=
  ∀ c, InIdeal A c → {i | b i ⊆ c}.Finite

theorem noCapture_iff : NoCapture A b ↔
    ∀ W : Set ℕ, W.Infinite → ¬ InIdeal A (⋃ i ∈ W, b i) := by
  constructor
  · intro h W hw e
    exact hw ((h _ e).subset (fun i hi => subset_iUnion₂_of_subset i hi Subset.rfl))
  intro h c hc
  by_contra e
  exact h _ e (hc.mono (by
    intro x hx
    obtain ⟨_,m,k⟩ := mem_iUnion₂.mp hx
    exact m k))

theorem blockSS_iff_union : BlockSS A ↔
    ∀ b : ℕ → Set ℕ, BlockSeq b → FinPositive (generatedIdeal A) (range b) →
      ∃ W : Set ℕ, W.Infinite ∧ InIdeal A (⋃ i ∈ W, b i) := by
  constructor
  · intro h t ht hp
    obtain ⟨c,hc,h⟩ := h t ht hp
    exact ⟨_,h,hc.mono (by
      intro x hx
      obtain ⟨_,m,k⟩ := mem_iUnion₂.mp hx
      exact m k)⟩
  intro h t ht hp
  obtain ⟨W,hw,hc⟩ := h t ht hp
  exact ⟨_,hc,hw.mono (fun i hi => subset_iUnion₂_of_subset i hi Subset.rfl)⟩

theorem BlockSeq.unique (h : BlockSeq b) {i j x} (a : x ∈ b i) (d : x ∈ b j) : i = j := by
  rcases lt_trichotomy i j with l | e | l
  · exact (lt_irrefl _ (h.sep l _ a _ d)).elim
  · exact e
  exact (lt_irrefl _ (h.sep l _ d _ a)).elim

theorem BlockSeq.injective (h : BlockSeq b) : Function.Injective b := by
  intro i j e
  obtain ⟨x,m⟩ := h.live i
  exact h.unique m (e ▸ m)

theorem BlockSeq.touch (h : BlockSeq b) {c : Set ℕ} (hc : c.Finite) :
    {i | (b i ∩ c).Nonempty}.Finite := by
  have sub (x) : {i | x ∈ b i}.Subsingleton := fun _ m _ n => h.unique m n
  apply (hc.biUnion (t := fun x => {i | x ∈ b i}) fun x _ => (sub x).finite).subset
  rintro _ ⟨x,hx,hc'⟩
  exact mem_iUnion₂.mpr ⟨x,hc',hx⟩

theorem omegaBlockSS_of_ss (h : SS A) : OmegaBlockSS A := by
  intro B _ pos
  obtain ⟨c,hc,hh⟩ := (ss_iff_generated.mp h).simultaneous (fun i => range (B i)) pos
  refine ⟨_,hc,fun i e => hh i ((e.image (B i)).subset ?_)⟩
  rintro _ ⟨⟨n,rfl⟩,hs⟩
  exact ⟨n,hs,rfl⟩

theorem OmegaBlockSS.block (h : OmegaBlockSS A) : BlockSS A := by
  intro b hb hp
  obtain ⟨c,m,k⟩ := h (fun _ => b) (fun _ => hb) (fun _ => hp)
  exact ⟨c,m,k 0⟩

/-- The singleton tests already witness tightness. -/
theorem OmegaBlockSS.tight (h : OmegaBlockSS A) (ha : R0.AlmostDisjoint A) :
    Tight A := by
  refine ⟨ha,?_⟩
  intro X hx
  have hi (i) : (X i).Infinite := fun fin => hx i (inIdeal_of_finite _ fin)
  let f i := Nat.nth (X i).Mem
  have m (i) : StrictMono (f i) := Nat.nth_strictMono (p := (· ∈ X i)) (hi i)
  have r (i) : range (f i) = X i := Nat.range_nth_of_infinite (p := (· ∈ X i)) (hi i)
  let B (i j : ℕ) : Set ℕ := {f i j}
  have seq (i) : BlockSeq (B i) := by
    refine ⟨fun _ => finite_singleton _,fun _ => singleton_nonempty _,?_⟩
    rintro j k l _ rfl _ rfl
    exact m i l
  have pos (i) : FinPositive (generatedIdeal A) (range (B i)) := by
    refine ⟨forall_mem_range.mpr (fun j => ⟨(seq i).fin j,(seq i).live j⟩),?_⟩
    intro c hc
    have ns : ¬ range (f i) ⊆ c := by
      rw [r]
      exact fun e => hx i (InIdeal.mono hc e)
    obtain ⟨_,⟨j,rfl⟩,no⟩ := not_subset.mp ns
    exact ⟨B i j,mem_range_self j,disjoint_singleton_left.mpr no⟩
  obtain ⟨c,hc,hh⟩ := h B seq pos
  refine ⟨c,hc,fun i => ((hh i).image (m i).injective.injOn).mono ?_⟩
  rintro _ ⟨j,l,rfl⟩
  exact ⟨r i ▸ mem_range_self j,l (mem_singleton _)⟩

end InfinitaryCombinatorics.MADTheory
