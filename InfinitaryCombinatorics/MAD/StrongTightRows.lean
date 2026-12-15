import InfinitaryCombinatorics.MAD.StrongTightIdeal

/-!
# The row characterization of strongly tight MAD families

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Lemma 19.
A finite-multiplicity selector is obtained by ranking a countable
sample. Merely choosing a new member whenever possible would leave
unspecified the case where all candidates were used before.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

/-- Infinite rows can be thinned to countable infinite rows. All
finite rows survive unchanged. -/
theorem sample_row {α : Type} {S : Set α} (h : S.Nonempty) :
    ∃ T ⊆ S, T.Nonempty ∧ T.Countable ∧ (T.Finite → S ⊆ T) := by
  by_cases hf : S.Finite
  · exact ⟨S,subset_rfl,h,hf.countable,fun _ => subset_rfl⟩
  let u := Set.Infinite.natEmbedding S hf
  let e := fun n => (u n).val
  have inj : Function.Injective e := Subtype.val_injective.comp u.injective
  exact ⟨range e,range_subset_iff.mpr fun n => (u n).property,range_nonempty e,
    countable_range e,fun fin => (infinite_range_of_injective inj fin).elim⟩

/-- A countable family of nonempty rows admits a finite-to-one
choice exactly when no finite set contains infinitely many rows.
No pairwise disjointness, and no fixed finite bound on the fibres,
is required. -/
theorem finite_use_iff {α : Type} {S : ℕ → Set α} (h : ∀ n, (S n).Nonempty) :
    (∃ f, (∀ n, f n ∈ S n) ∧ FiniteToOne f) ↔
    ∀ F : Set α, F.Finite → {n | S n ⊆ F}.Finite := by
  classical
  constructor
  · rintro ⟨f,hf,fin⟩ F hF
    exact (fin F hF).subset (fun n sub => sub (hf n))
  intro small
  choose T sub ne ct same using fun n => sample_row (h n)
  let U := ⋃ n, T n
  have mem (n) : T n ⊆ U := subset_iUnion _ n
  haveI : Countable U := countable_coe_iff.mpr (countable_iUnion ct)
  obtain ⟨e,he⟩ := Countable.exists_injective_nat U
  let c (a : α) := if ha : a ∈ U then e ⟨a,ha⟩ else 0
  have inj : InjOn c U := by
    intro a ha b hb eq
    simp only [c,dif_pos ha,dif_pos hb] at eq
    exact congrArg Subtype.val (he eq)
  let rank (n : ℕ) (a : α) := min n (c a)
  have sel (n : ℕ) : ∃ a ∈ T n, ∀ b ∈ T n, rank n b ≤ rank n a := by
    have bd : BddAbove (rank n '' T n) := ⟨n,by
      rintro _ ⟨a,_,rfl⟩
      exact min_le_left _ _⟩
    obtain ⟨a,ha,eq⟩ := Nat.sSup_mem ((ne n).image (rank n)) bd
    exact ⟨a,ha,fun b hb => (le_csSup bd (mem_image_of_mem _ hb)).trans_eq eq.symm⟩
  choose f hf best using sel
  refine ⟨f,fun n => sub n (hf n),(finiteToOne_iff _).mpr fun a => ?_⟩
  let F := {b ∈ U | c b ≤ c a}
  have fin : F.Finite := by
    apply Set.Finite.of_finite_image (f := c) _ (inj.mono (show F ⊆ U from fun _ h => h.1))
    apply (finite_Iic (c a)).subset
    rintro _ ⟨b,hb,rfl⟩
    exact hb.2
  apply ((finite_Iic (c a)).union (small F fin)).subset
  intro n hn
  have eq : f n = a := hn
  rcases le_or_gt n (c a) with le|lt
  · exact Or.inl le
  have incl : T n ⊆ F := by
    intro b hb
    have bnd := best n b hb
    rw [eq] at bnd
    unfold rank at bnd
    exact ⟨mem n hb,by omega⟩
  exact Or.inr ((same n (fin.subset incl)).trans incl)

variable {A : Set (Set ℕ)} {X : ℕ → Set ℕ}

/-- Uncovered part of a row after removing all of its infinite traces. -/
def leftover (A : Set (Set ℕ)) (s : Set ℕ) := s \ ⋃ a ∈ traces A s, a

theorem leftover_orthogonal {s : Set ℕ} : leftover A s ∈ Orthogonal A := by
  intro a ha
  by_contra hi
  change (leftover A s ∩ a).Infinite at hi
  have tr : a ∈ traces A s := ⟨ha,by apply hi.mono; exact (fun _ h => ⟨h.1.1,h.2⟩)⟩
  obtain ⟨x,hx,hxa⟩ := hi.nonempty
  exact hx.2 (mem_iUnion₂.mpr ⟨a,tr,hxa⟩)

theorem leftover_finite (ha : MAD A) (s : Set ℕ) : (leftover A s).Finite := by
  by_contra hi
  obtain ⟨a,hm,hit⟩ := ha.2 _ hi
  exact hit (leftover_orthogonal a hm)

/-- Tags permit an uncovered infinite row to use a private singleton.
In a maximal family this case disappears. -/
noncomputable def tags (A : Set (Set ℕ)) (X : ℕ → Set ℕ) (n : ℕ) : Set (Set ℕ) := by
  classical
  exact if (leftover A (X n)).Infinite then {{n}} else traces A (X n)

theorem finite_use_tags (hx : StrongTest (generatedIdeal A) X) :
    ∃ f, (∀ n, f n ∈ tags A X n) ∧ FiniteToOne f := by
  classical
  refine (finite_use_iff (S := tags A X) ?_).mpr ?_
  swap
  · intro F hF
    have small : InIdeal A (⋃ a ∈ F ∩ A, a) :=
      ⟨_,hF.inter_of_left _,inter_subset_right,AlmostSubset.refl _⟩
    have inj : Function.Injective (fun n : ℕ => ({n} : Set ℕ)) :=
      by intro i j e;simpa using e
    apply ((hF.preimage inj.injOn).union (hx.2 (⋃ a ∈ F ∩ A, a) small)).subset
    intro n sub
    by_cases e : (leftover A (X n)).Infinite
    · exact Or.inl (sub (by simp [tags,e]))
    right
    apply (not_infinite.mp e).subset
    intro x hm
    refine ⟨hm.1,fun hu => ?_⟩
    obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp hu
    exact hm.2 (mem_iUnion₂.mpr ⟨a,⟨sub (by simpa [tags,e] using ha),ha.1⟩,hxa⟩)
  intro n
  by_cases e : (leftover A (X n)).Infinite
  · simp [tags,e]
  simp only [tags,if_neg e]
  by_contra bad
  apply e
  apply (hx.1 n).mono
  intro x hm
  refine ⟨hm,fun hu => ?_⟩
  obtain ⟨a,ha,_⟩ := mem_iUnion₂.mp hu
  exact bad ⟨a,ha⟩

/-- Stronger than merely avoiding almost inclusion: after thinning,
every small set has infinite trace on only finitely many rows. This
form also works for nonmaximal families. -/
theorem thin_strong_test (ha : ADFamily A) (hx : StrongTest (generatedIdeal A) X) :
    ∃ Y : ℕ → Set ℕ, (∀ n, Y n ⊆ X n ∧ (Y n).Infinite) ∧
      ∀ b, InIdeal A b → {n | (Y n ∩ b).Infinite}.Finite := by
  classical
  obtain ⟨f,hf,fin⟩ := finite_use_tags hx
  let Y (n : ℕ) := if (leftover A (X n)).Infinite then leftover A (X n) else X n ∩ f n
  refine ⟨Y,fun n => ?_,fun b hb => (fin _ (ideal_traces_finite ha hb)).subset ?_⟩
  · by_cases e : (leftover A (X n)).Infinite
    · rw [show Y n = leftover A (X n) from if_pos e]
      exact ⟨diff_subset,e⟩
    have tr : f n ∈ traces A (X n) := by simpa [tags,e] using hf n
    rw [show Y n = X n ∩ f n from if_neg e]
    exact ⟨inter_subset_left,tr.2⟩
  intro n hit
  by_cases e : (leftover A (X n)).Infinite
  · have bad : (leftover A (X n) ∩ b).Infinite := by simpa [Y,e] using hit
    exact (bad ((orthogonal_generated_iff.mpr leftover_orthogonal) b hb)).elim
  have tr : f n ∈ traces A (X n) := by simpa [tags,e] using hf n
  have hit' : ((X n ∩ f n) ∩ b).Infinite := by simpa [Y,e] using hit
  exact ⟨tr.1,by apply hit'.mono; exact (fun _ h => ⟨h.2,h.1.2⟩)⟩

/-- Lemma 19, retaining inclusions rather than almost inclusions.
The finite-use condition refers to parent MAD members. -/
theorem strongly_tight_iff (ha : MAD A) :
    StronglyTight (generatedIdeal A) ↔
    ∀ B : ℕ → Set ℕ, (∀ n, (B n).Infinite) →
      ∀ f : ℕ → Set ℕ, (∀ n, f n ∈ A) → (∀ n, B n ⊆ f n) → FiniteToOne f →
        ∃ b, InIdeal A b ∧ ∀ n, (B n ∩ b).Nonempty := by
  constructor
  · intro h B hi f hf sub fin
    apply h B
    refine ⟨hi,fun b hb => (fin _ (ideal_traces_finite ha.1.2 hb)).subset ?_⟩
    intro n hn
    have inf : (B n ∩ b).Infinite := by
      apply ((hi n).diff (show (B n \ b).Finite from hn)).mono
      exact (fun x hx =>
        ⟨hx.1,by_contra fun he => hx.2 ⟨hx.1,he⟩⟩)
    exact ⟨hf n,by apply inf.mono; exact (fun x hx => ⟨hx.2,sub n hx.1⟩)⟩
  intro h S hs
  obtain ⟨f,hf,fin⟩ := finite_use_tags hs
  have ht (n) : f n ∈ traces A (S n) := by
    simpa [tags,show ¬ (leftover A (S n)).Infinite from not_infinite.mpr
      (leftover_finite ha _)] using hf n
  obtain ⟨b,hb,hit⟩ := h (fun n => S n ∩ f n) (fun n => (ht n).2)
    f (fun n => (ht n).1) (fun _ => inter_subset_right) fin
  refine ⟨b,hb,fun n => ?_⟩
  obtain ⟨x,hx,mem⟩ := hit n
  exact ⟨x,hx.1,mem⟩

end InfinitaryCombinatorics.MADTheory
