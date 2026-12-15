import InfinitaryCombinatorics.MAD.StrongTightRows

/-!
# Strong tightness along arbitrary Katětov reductions of AD ideals

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Lemma 20(3).
An image may be finite. Select an infinite fibre *in that row* and
use tallness to show there are only finitely many such rows. After
the trace thinning one needs an AD generating family only in the
target ideal, not on the source side.
-/

namespace InfinitaryCombinatorics
open Set SetIdeal

namespace SetIdeal
variable {I : SetIdeal ℕ}

theorem WeakTightIdeal.tall (h : WeakTightIdeal I) : Tall I := by
  intro s hs
  by_cases e : I.Small (· ∈ s)
  · exact ⟨s,subset_rfl,hs,e⟩
  obtain ⟨b,hb,inf⟩ := h (fun _ => s) (fun _ => e)
  obtain ⟨_,hit⟩ := inf.nonempty
  exact ⟨s ∩ b,inter_subset_left,hit,I.subset_small hb (fun _ h => h.2)⟩

/-- A finite range on an infinite row yields an infinite fibre
inside the row itself, without assumptions on global fibres. -/
theorem infinite_in_row {Y : Set ℕ} {f : ℕ → ℕ}
    (hy : Y.Infinite) (fin : (f '' Y).Finite) :
    ∃ i : ℕ, (Y ∩ f ⁻¹' {i}).Infinite := by
  by_contra! h
  apply hy
  apply (fin.biUnion fun i _ => h i).subset
  intro x hx
  exact mem_iUnion₂.mpr ⟨f x,mem_image_of_mem _ hx,hx,rfl⟩

/-- A tall ideal detects infinitely many finite images, even if the
images move between different values of the map. -/
theorem Tall.finite_collapses (ht : Tall I) (adm : Admissible I) {f : ℕ → ℕ} {Y : ℕ → Set ℕ}
    (hi : ∀ n, (Y n).Infinite)
    (hit : ∀ b : Set ℕ, I.Small (· ∈ b) → {n | (Y n ∩ f ⁻¹' b).Infinite}.Finite) :
    {n | (f '' Y n).Finite}.Finite := by
  classical
  let E := {n | (f '' Y n).Finite}
  choose! i hi' using fun n (hn : n ∈ E) => infinite_in_row (hi n) hn
  have inside (b : Set ℕ) (hb : I.Small (· ∈ b)) : {n ∈ E | i n ∈ b}.Finite := by
    apply (hit _ hb).subset
    rintro n ⟨hn,mem⟩
    have inf : (Y n ∩ f ⁻¹' {i n}).Infinite := hi' n hn
    apply inf.mono
    intro x hx
    refine ⟨hx.1,?_⟩
    change f x ∈ b
    rw [show f x = i n from hx.2]
    exact mem
  by_cases fin : (i '' E).Finite
  · exact (inside _ (adm.finite_small fin)).subset (fun n hn =>
      ⟨hn,mem_image_of_mem _ hn⟩)
  obtain ⟨b,sub,inf,hb⟩ := ht _ fin
  apply False.elim
  apply inf
  apply ((inside b hb).image i).subset
  intro x hx
  obtain ⟨n,hn,rfl⟩ := sub hx
  exact ⟨n,⟨hn,hx⟩,rfl⟩

end SetIdeal

namespace MADTheory
variable {I : SetIdeal ℕ} {A B : Set (Set ℕ)}

/-- Katětov upward transfer when the target is AD generated. -/
theorem strongly_tight_of_katetov (hi : Admissible I) (h : StronglyTight I)
    (hb : ADFamily B) (hk : Katetov I (generatedIdeal B)) :
    StronglyTight (generatedIdeal B) := by
  classical
  obtain ⟨f,hf⟩ := hk
  intro X hx
  obtain ⟨Y,row,test⟩ := thin_strong_test hb hx
  let E := {n | (f '' Y n).Finite}
  have hit (a : Set ℕ) (ha : I.Small (· ∈ a)) :
      {n | (Y n ∩ f ⁻¹' a).Infinite}.Finite := test _ (hf _ ha)
  have fin : E.Finite :=
    ((h.tight hi).weak hi).tall.finite_collapses hi (fun n => (row n).2) hit
  let Z (n : ℕ) := if n ∈ E then (univ : Set ℕ) else f '' Y n
  have hz : StrongTest I Z := by
    refine ⟨fun n => ?_,fun a ha => (fin.union (hit a ha)).subset ?_⟩
    · by_cases e : n ∈ E
      · simpa [Z,e] using (infinite_univ : (univ : Set ℕ).Infinite)
      simpa only [Z,if_neg e] using (show (f '' Y n).Infinite from e)
    intro n hn
    by_cases e : n ∈ E
    · exact Or.inl e
    right
    have sm : (f '' Y n \ a).Finite := by
      simpa only [Z,if_neg e] using (show (Z n \ a).Finite from hn)
    intro bad
    apply e
    apply (sm.union (bad.image f)).subset
    rintro _ ⟨x,mem,rfl⟩
    by_cases hx : f x ∈ a
    · exact Or.inr ⟨x,⟨mem,hx⟩,rfl⟩
    exact Or.inl ⟨mem_image_of_mem _ mem,hx⟩
  obtain ⟨a,ha,meets⟩ := h Z hz
  choose x mem using fun n => (row n).2.nonempty
  have low : InIdeal B (f ⁻¹' a) := hf _ ha
  refine ⟨(f ⁻¹' a) ∪ x '' E,low.union (inIdeal_of_finite B (fin.image x)),fun n => ?_⟩
  by_cases e : n ∈ E
  · exact ⟨x n,(row n).1 (mem n),Or.inr (mem_image_of_mem _ e)⟩
  have good : (f '' Y n ∩ a).Nonempty := by simpa [Z,e] using meets n
  obtain ⟨_,⟨y,hy,rfl⟩,mem⟩ := good
  exact ⟨y,(row n).1 hy,Or.inl mem⟩

theorem strongly_tight_mad_transfer (ha : MAD A) (hb : MAD B)
    (h : StronglyTight (generatedIdeal A))
    (hk : Katetov (generatedIdeal A) (generatedIdeal B)) :
    StronglyTight (generatedIdeal B) :=
  strongly_tight_of_katetov (generated_admissible ha.1) h hb.1.2 hk

end MADTheory
end InfinitaryCombinatorics
