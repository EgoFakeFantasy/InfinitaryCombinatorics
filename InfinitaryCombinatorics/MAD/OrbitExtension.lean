import InfinitaryCombinatorics.MAD.OrbitShift
import InfinitaryCombinatorics.MAD.PositiveDiagonal

/-!
# Sparse one-step extensions

For the generic existence construction with b = c (Guzmán, §5, Theorem 55),
we use a stronger separation invariant and bound both the old injections
and their partial inverses. This argument does not need a category
hypothesis, nor does it assert the more general non-meagre threshold in
Proposition 46.
-/

namespace InfinitaryCombinatorics.MADTheory.Orbit
open Set Invariants Cardinal

noncomputable section

variable {G : Scale} {S : Set Shift} {A : Set (Set ℕ)} {s : Set ℕ}

theorem Good.insert_seed (hg : Good S A) (hb : Bounds G S) (hs : s.Infinite)
    (ht : Thin G s) (ho : s ∈ Orthogonal (family S A)) : Good S (insert s A) := by
  have disj {p q : Point} {w : Word} (hw : Over S w) (he : Path w p q)
      (hp : On p s) (hq : Seed A q) : False := by
    obtain ⟨a,ha,hq'⟩ := hq
    exact finite_inter.mp (orbit_orthogonal hw ho _ (subset_family S hg.ad ha)) q
      (on_orbit.mpr ⟨p,hp,he⟩) hq'
  refine ⟨ad_insert_orthogonal hg.ad hs
    (fun a ha => ho a (subset_family S hg.ad ha)),hg.free,?_⟩
  intro w hw hr p q hp hq he
  rcases hp with ⟨a,rfl|ha,hp⟩ <;> rcases hq with ⟨b,rfl|hb',hq⟩
  · have e := ht hp hq (hb.path hw he)
    subst q
    exact hg.free hw hr he
  · exact (disj hw he hp ⟨b,hb',hq⟩).elim
  · exact (disj hw.rev he.rev hq ⟨a,ha,hp⟩).elim
  · exact hg.sep hw hr ⟨a,ha,hp⟩ ⟨b,hb',hq⟩ he

theorem family_small (hs : #S < boundingNumber) (ha : #A < boundingNumber) :
    #(family S A) < boundingNumber :=
  (family_card (le_max_left ℵ₀ (max #S #A))
    ((le_max_left #S #A).trans (le_max_right _ _))
    ((le_max_right #S #A).trans (le_max_right _ _))).trans_lt
      (max_lt aleph0_lt_boundingNumber (max_lt hs ha))

/-- Add one generator into a prescribed infinite orthogonal set.
There is no smallness assumption on the seed family here. -/
theorem Good.orthogonal_shift (hg : Good S A) (hs : #S < boundingNumber)
    (hi : s.Infinite) (ho : s ∈ Orthogonal (family S A)) :
    ∃ f : Shift, range f ⊆ s ∧ Good (insert f S) A := by
  obtain ⟨G,hb⟩ := bounded hs
  obtain ⟨f,ht,hf,hsub,_⟩ := thin_rows G (fun _ => s) (fun _ => hi)
  have h : range f ⊆ s := hsub.trans (iUnion_subset fun _ => Subset.rfl)
  exact ⟨f,h,hg.insert_shift hb hf ht
    (fun b hm => (ho b hm).subset (fun _ hx => ⟨h hx.1,hx.2⟩))⟩

theorem Good.positive_shift (hg : Good S A) (hs : #S < boundingNumber)
    (ha : #A < boundingNumber) (hp : ¬ InIdeal (family S A) s) :
    ∃ f : Shift, range f ⊆ s ∧ Good (insert f S) A := by
  obtain ⟨b,hsub,hi,ho⟩ := small_escape hg.family_ad hp
    ((family_small hs ha).trans_le boundingNumber_le_almostDisjointnessNumber)
  obtain ⟨f,hf,hg'⟩ := hg.orthogonal_shift hs hi ho
  exact ⟨f,hf.trans hsub,hg'⟩

/-- Add a single seed meeting countably many arbitrary positive rows.
The output stays inside the union, so the same step also handles
complete separability. -/
theorem Good.positive_seed (hg : Good S A) (hs : #S < boundingNumber)
    (ha : #A < boundingNumber) (X : ℕ → Set ℕ)
    (hx : ∀ i, ¬ InIdeal (family S A) (X i)) :
    ∃ b ⊆ ⋃ i, X i, (∀ i, (X i ∩ b).Infinite) ∧ Good S (insert b A) := by
  obtain ⟨G,hb⟩ := bounded hs
  obtain ⟨s,_,ho,hi⟩ := simultaneous_escape hg.family_ad (family_small hs ha) X hx
  obtain ⟨f,ht,_,hf,hh⟩ := thin_rows G (fun n => X n ∩ s) hi
  have hsub : range f ⊆ s := hf.trans (iUnion_subset fun _ => inter_subset_right)
  refine ⟨range f,hf.trans (iUnion_mono fun _ => inter_subset_left),
    fun i => by apply (hh i).mono; exact fun _ h => ⟨h.1.1,h.2⟩,
    hg.insert_seed hb (infinite_range_of_injective f.injective) ht ?_⟩
  exact fun a hm => (ho a hm).subset fun _ h => ⟨hsub h.1,h.2⟩

/-- Rowwise formulation for prescribed infinite old-orthogonal sets,
in the stronger seed invariant. No pairwise disjointness is needed. -/
theorem Good.orthogonal_rows (hg : Good S A) (hs : #S < boundingNumber)
    (ha : #A < boundingNumber) (X : ℕ → Set ℕ)
    (hi : ∀ i, (X i).Infinite) (ho : ∀ i, X i ∈ Orthogonal (family S A)) :
    ∃ D : ℕ → Set ℕ, (∀ i, D i ⊆ X i ∧ (D i).Infinite) ∧
      Good S (insert (⋃ i, D i) A) := by
  obtain ⟨b,h,hi',hg'⟩ := hg.positive_seed hs ha X
    (fun i => orthogonal_positive (hi i) (ho i))
  refine ⟨fun i => X i ∩ b,fun i => ⟨inter_subset_left,hi' i⟩,?_⟩
  rw [← iUnion_inter, inter_eq_right.mpr h]
  exact hg'

end
end InfinitaryCombinatorics.MADTheory.Orbit
