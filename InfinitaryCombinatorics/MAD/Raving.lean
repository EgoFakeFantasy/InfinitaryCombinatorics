import InfinitaryCombinatorics.MAD.StrongTightIdeal

/-!
# Raving ideals, with exceptional rows accounted for

Chodounský–Guzmán, *Indestructibility of ideals and MAD families*,
Definitions 53 and 71 and Lemma 72; Brendle–Guzmán–Hrušák–Raghavan,
arXiv:2206.14936, Definition 18(4–5) and Lemma 20(1).

A locally finite sequence may have finitely many empty rows. We use
the survey's eventual conclusion, and prove equivalence to hitting
every row when all the rows are nonempty. A row containing the empty
block is not an empty row.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set

variable {I J : SetIdeal ℕ} {X : ℕ → Set (Set ℕ)}

/-- A sequence of rows of finite sets. Outside finitely many rows,
which can depend on b, some block avoids b. -/
def UniversalGamma (I : SetIdeal ℕ) (X : ℕ → Set (Set ℕ)) : Prop :=
  (∀ n, ∀ s ∈ X n, s.Finite) ∧
    ∀ b : Set ℕ, I.Small (· ∈ b) → {n | ¬ ∃ s ∈ X n, Disjoint s b}.Finite

def Raving (I : SetIdeal ℕ) : Prop :=
  ∀ X, UniversalGamma I X →
    ∃ b : Set ℕ, I.Small (· ∈ b) ∧ {n | ¬ ∃ s ∈ X n, s ⊆ b}.Finite

theorem Raving.select (h : Raving I) (hi : Admissible I) (hx : UniversalGamma I X)
    (hne : ∀ n, (X n).Nonempty) :
    ∃ b : Set ℕ, I.Small (· ∈ b) ∧ ∀ n, ∃ s ∈ X n, s ⊆ b := by
  obtain ⟨b,hb,bad⟩ := h X hx
  choose t ht using hne
  let F := {n | ¬ ∃ s ∈ X n, s ⊆ b}
  have fin : (⋃ n ∈ F, t n).Finite := bad.biUnion (fun n _ => hx.1 n _ (ht n))
  refine ⟨b ∪ ⋃ n ∈ F, t n, I.union_small hb (hi.finite_small fin), fun n => ?_⟩
  by_cases good : ∃ s ∈ X n, s ⊆ b
  · obtain ⟨s,hs,sub⟩ := good
    exact ⟨s,hs,sub.trans subset_union_left⟩
  exact ⟨t n,ht n,fun x hx => Or.inr (mem_iUnion₂.mpr ⟨n,good,hx⟩)⟩

theorem raving_iff (hi : Admissible I) :
    Raving I ↔ ∀ X, UniversalGamma I X → (∀ n, (X n).Nonempty) →
      ∃ b : Set ℕ, I.Small (· ∈ b) ∧ ∀ n, ∃ s ∈ X n, s ⊆ b := by
  classical
  refine ⟨fun h _ hx ne => h.select hi hx ne,fun sel X hx => ?_⟩
  let Y (n : ℕ) := if (X n).Nonempty then X n else {∅}
  have incl (n) : X n ⊆ Y n := fun s hs => by
    simpa [Y,show (X n).Nonempty from ⟨s,hs⟩] using hs
  have hy : UniversalGamma I Y := by
    refine ⟨fun n s hs => ?_,fun b hb => (hx.2 b hb).subset ?_⟩
    · by_cases ne : (X n).Nonempty
      · exact hx.1 n s (by simpa [Y,ne] using hs)
      · have e : s = ∅ := by simpa [Y,ne] using hs
        exact e ▸ finite_empty
    intro n bad
    rintro ⟨s,hs,ds⟩
    exact bad ⟨s,incl _ hs,ds⟩
  have ne (n) : (Y n).Nonempty := by
    by_cases e : (X n).Nonempty
    · exact e.mono (incl n)
    · simp [Y,e]
  obtain ⟨b,hb,hit⟩ := sel Y hy ne
  refine ⟨b,hb,(hx.2 ∅ I.empty_small).subset ?_⟩
  intro n bad
  rintro ⟨s,hs,_⟩
  obtain ⟨t,ht,sub⟩ := hit n
  exact bad ⟨t,by simpa [Y,show (X n).Nonempty from ⟨s,hs⟩] using ht,sub⟩

theorem Raving.of_katetov (h : Raving I) (hk : Katetov I J) : Raving J := by
  obtain ⟨f,hf⟩ := hk
  intro X hx
  let Y (n : ℕ) := Set.image f '' X n
  have hy : UniversalGamma I Y := by
    refine ⟨?_,fun b hb => (hx.2 _ (hf b hb)).subset ?_⟩
    · rintro n _ ⟨s,hs,rfl⟩
      exact (hx.1 n _ hs).image _
    intro n bad
    rintro ⟨s,hs,ds⟩
    apply bad
    refine ⟨_,mem_image_of_mem _ hs,Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨x,hx,rfl⟩ mem
    exact Set.disjoint_left.mp ds hx mem
  obtain ⟨b,hb,e⟩ := h Y hy
  refine ⟨f ⁻¹' b,hf b hb,e.subset ?_⟩
  intro n bad
  rintro ⟨_,⟨t,ht,rfl⟩,sub⟩
  exact bad ⟨t,ht,fun x hx => sub (mem_image_of_mem _ hx)⟩

theorem Raving.strong (h : Raving I) (hi : Admissible I) : StronglyTight I := by
  intro S hs
  let X (n : ℕ) := (fun x : ℕ => ({x} : Set ℕ)) '' S n
  have hx : UniversalGamma I X := by
    refine ⟨?_,fun b hb => (hs.2 b hb).subset ?_⟩
    · rintro _ _ ⟨x,_,rfl⟩
      exact finite_singleton x
    intro n bad
    apply almostSubset_of_subset
    intro x hx
    by_contra nmem
    exact bad ⟨{x},mem_image_of_mem _ hx,Set.disjoint_singleton_left.mpr nmem⟩
  obtain ⟨b,hb,hit⟩ := h.select hi hx (fun n => (hs.1 n).nonempty.image _)
  refine ⟨b,hb,fun n => ?_⟩
  obtain ⟨_,⟨x,hx,rfl⟩,sub⟩ := hit n
  exact ⟨x,hx,sub (mem_singleton _)⟩

theorem Raving.shelahSteprans (h : Raving I) (hi : Admissible I) : ShelahSteprans I := by
  intro F hf
  let X (n : ℕ) := {s ∈ F | Disjoint s (Iic n)}
  have pos (n) : FinPositive I (X n) := hf.avoid (hi.finite_small (finite_Iic n))
  have hx : UniversalGamma I X := ⟨fun n s hs => ((pos n).1 s hs).1,
    fun b hb => finite_empty.subset (fun n bad => (bad ((pos n).2 b hb)).elim)⟩
  obtain ⟨b,hb,hit⟩ := h.select hi hx (fun n => by
    obtain ⟨s,hs,_⟩ := (pos n).2 _ I.empty_small
    exact ⟨s,hs⟩)
  refine ⟨b,hb,fun fin => ?_⟩
  have fu := fin.sUnion (fun s hs => (hf.1 s hs.1).1)
  obtain ⟨n,hn⟩ := fu.bddAbove
  obtain ⟨s,⟨hs,ds⟩,sb⟩ := hit n
  obtain ⟨x,hx⟩ := (hf.1 s hs).2
  exact Set.disjoint_left.mp ds hx (hn (mem_sUnion.mpr ⟨s,⟨hs,sb⟩,hx⟩))

theorem Raving.not_wt (h : Raving I) (hi : Admissible I) : ¬ Katetov I wtIdeal :=
  ((h.strong hi).tight hi).weak hi |>.not_wt

end InfinitaryCombinatorics.SetIdeal
