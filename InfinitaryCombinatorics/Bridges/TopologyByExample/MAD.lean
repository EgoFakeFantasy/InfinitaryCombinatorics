/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified for InfinitaryCombinatorics, Lean 4.30. See docs/TopologyByExample.md.
-/
import InfinitaryCombinatorics.MAD.Ideal
import InfinitaryCombinatorics.Invariants.Bounding

namespace InfinitaryCombinatorics.TBE
open Set

/-- An almost-disjoint family consists of infinite sets with finite pairwise intersections. -/
structure IsAlmostDisjointFamily (𝒜 : Set (Set ℕ)) : Prop where
  /-- Each member is infinite. -/
  infinite_members : ∀ A ∈ 𝒜, A.Infinite
  /-- Distinct members meet in a finite set. -/
  finite_inter : 𝒜.Pairwise fun A B => (A ∩ B).Finite

/-- A maximal almost-disjoint family meets every infinite set infinitely in some member. -/
structure IsMaximalAlmostDisjointFamily (𝒜 : Set (Set ℕ)) : Prop
    extends IsAlmostDisjointFamily 𝒜 where
  /-- Every infinite set has infinite intersection with a member. -/
  meets_infinite : ∀ B : Set ℕ, B.Infinite → ∃ A ∈ 𝒜, (A ∩ B).Infinite

theorem ad_iff {A : Set (Set ℕ)} : IsAlmostDisjointFamily A ↔ ADFamily A :=
  ⟨fun h => ⟨h.infinite_members, fun _ ha _ hb => h.finite_inter ha hb⟩,
    fun h => ⟨h.1, fun _ ha _ hb => h.2 _ ha _ hb⟩⟩

/-- The topology convention admits finite maximal families. -/
theorem mad_iff {A : Set (Set ℕ)} :
    MAD A ↔ A.Infinite ∧ IsMaximalAlmostDisjointFamily A := by
  constructor
  · rintro ⟨⟨hi,ha⟩,hm⟩
    refine ⟨hi, ad_iff.mpr ha, fun s hs => ?_⟩
    obtain ⟨a,h,h'⟩ := hm s hs
    exact ⟨a,h,inter_comm s a ▸ h'⟩
  · rintro ⟨hi,ha⟩
    refine ⟨⟨hi,ad_iff.mp ha.toIsAlmostDisjointFamily⟩, fun s hs => ?_⟩
    obtain ⟨a,h,h'⟩ := ha.meets_infinite s hs
    exact ⟨a,h,inter_comm a s ▸ h'⟩

namespace MADSlicing
noncomputable section
local infix:50 " ⊆* " => AlmostSubset

private theorem infinite_of_forall_exists_gt {s : Set ℕ} (h : ∀ n, ∃ i ∈ s, n < i) :
    s.Infinite := by
  intro hf
  obtain ⟨n,hn⟩ := hf.bddAbove
  obtain ⟨i,hi,he⟩ := h n
  exact he.not_ge (hn hi)

/-- A decreasing sequence admits a pseudointersection meeting every compatible test set. -/
theorem exists_almostSubset_meeting_infinite {Q K : ℕ → Set ℕ}
    (hQ : Antitone Q) (hK : ∀ k n, (K k ∩ Q n).Infinite) :
    ∃ E : Set ℕ, (∀ n, E ⊆* Q n) ∧ ∀ k, (K k ∩ E).Infinite := by
  classical
  choose a ha hlarge using fun (n : ℕ) (k : Fin (n + 1)) ↦ Invariants.infinite_tail_point (hK k.val n) (n+1)
  let E : Set ℕ := ⋃ n, range (a n)
  refine ⟨E, ?_, ?_⟩
  · intro m
    apply ((finite_lt_nat m).biUnion fun n _ ↦ finite_range (a n)).subset
    rintro x ⟨hx, hnot⟩
    obtain ⟨n, k, rfl⟩ := mem_iUnion.mp hx
    have hnm : n < m := lt_of_not_ge fun hmn ↦ hnot (hQ hmn (ha n k).2)
    exact mem_iUnion₂.mpr ⟨n, hnm, mem_range_self k⟩
  · intro k
    apply infinite_of_forall_exists_gt
    intro b
    let n := max b k
    let i : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le (le_max_right b k)⟩
    exact ⟨a n i, ⟨(ha n i).1, mem_iUnion.mpr ⟨n, mem_range_self i⟩⟩,
      (le_max_left b k).trans_lt (hlarge n i)⟩

/-- Family members meeting a given set infinitely. -/
def support (𝒜 : Set (Set ℕ)) (S : Set ℕ) : Set (Set ℕ) :=
  {A | A ∈ 𝒜 ∧ (A ∩ S).Infinite}

/-- Positivity means infinitely many members have infinite intersection. -/
def Positive (𝒜 : Set (Set ℕ)) (S : Set ℕ) : Prop := (support 𝒜 S).Infinite

/-- Supported members belong to the original family. -/
theorem support_subset (𝒜 : Set (Set ℕ)) (S : Set ℕ) : support 𝒜 S ⊆ 𝒜 :=
  fun _ h ↦ h.1

/-- Enlarging the tested set preserves each infinite intersection. -/
theorem support_mono {𝒜 : Set (Set ℕ)} {S T : Set ℕ} (hST : S ⊆ T) :
    support 𝒜 S ⊆ support 𝒜 T :=
  fun _ h ↦ ⟨h.1, h.2.mono (inter_subset_inter_right _ hST)⟩

/-- Almost inclusion also preserves each supported member. -/
theorem support_mono_almost {𝒜 : Set (Set ℕ)} {S T : Set ℕ} (hST : S ⊆* T) :
    support 𝒜 S ⊆ support 𝒜 T := by
  intro A hA
  refine ⟨hA.1, AlmostSubset.infinite ?_ hA.2⟩
  exact Set.Finite.subset hST (by intro x hx; exact ⟨hx.1.2, fun h ↦ hx.2 ⟨hx.1.1, h⟩⟩)

/-- Positivity is upward closed under almost inclusion. -/
theorem Positive.mono_almost {𝒜 : Set (Set ℕ)} {S T : Set ℕ}
    (hS : Positive 𝒜 S) (hST : S ⊆* T) : Positive 𝒜 T :=
  hS.mono (support_mono_almost hST)

/-- The whole underlying set is positive for any infinite family of infinite sets. -/
theorem positive_univ {𝒜 : Set (Set ℕ)} (h𝒜 : IsAlmostDisjointFamily 𝒜)
    (hInf : 𝒜.Infinite) : Positive 𝒜 univ := by
  have he : support 𝒜 univ = 𝒜 := by
    ext A
    simp only [support, mem_setOf_eq, inter_univ]
    exact ⟨And.left, fun h ↦ ⟨h, h𝒜.infinite_members A h⟩⟩
  simpa only [Positive, he] using hInf

/-- A positive tested set is infinite. -/
theorem Positive.infinite {𝒜 : Set (Set ℕ)} {S : Set ℕ}
    (hS : Positive 𝒜 S) : S.Infinite := by
  obtain ⟨A, hA⟩ := hS.nonempty
  exact hA.2.mono inter_subset_right

/-- The supported members cover all but finitely many points for a maximal family. -/
theorem almostSubset_sUnion_support {𝒜 : Set (Set ℕ)}
    (h𝒜 : IsMaximalAlmostDisjointFamily 𝒜) (S : Set ℕ) : S ⊆* ⋃₀ support 𝒜 S := by
  by_contra h
  obtain ⟨A, hA, hAS⟩ := h𝒜.meets_infinite (S \ ⋃₀ support 𝒜 S) h
  have hmem : A ∈ support 𝒜 S :=
    ⟨hA, hAS.mono (inter_subset_inter_right _ diff_subset)⟩
  have he : A ∩ (S \ ⋃₀ support 𝒜 S) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxA, _, hx⟩
    exact hx (mem_sUnion.mpr ⟨A, hmem, hxA⟩)
  exact hAS (he ▸ finite_empty)

/-- An almost-disjoint member has finite intersection with a finite union of other members. -/
theorem finite_inter_sUnion {𝒜 F : Set (Set ℕ)} (h𝒜 : IsAlmostDisjointFamily 𝒜)
    (hF : F.Finite) (hFA : F ⊆ 𝒜) {A : Set ℕ} (hA : A ∈ 𝒜) (hnot : A ∉ F) :
    (A ∩ ⋃₀ F).Finite := by
  have h := hF.biUnion fun B hB ↦ h𝒜.finite_inter hA (hFA hB)
    (fun he ↦ hnot (he ▸ hB))
  apply h.subset
  rintro x ⟨hxA, B, hBF, hxB⟩
  exact mem_iUnion₂.mpr ⟨B, hBF, hxA, hxB⟩

/-- Removing finitely many family members leaves infinitely many points of a positive set. -/
theorem Positive.infinite_sdiff_sUnion {𝒜 F : Set (Set ℕ)}
    (h𝒜 : IsAlmostDisjointFamily 𝒜) {S : Set ℕ} (hS : Positive 𝒜 S)
    (hF : F.Finite) (hFA : F ⊆ 𝒜) : (S \ ⋃₀ F).Infinite := by
  obtain ⟨A, hAS, hnot⟩ := (hS.diff hF).nonempty
  have hsmall := finite_inter_sUnion h𝒜 hF hFA hAS.1 hnot
  apply (hAS.2.diff hsmall).mono
  rintro x ⟨hx, hnot⟩
  exact ⟨hx.2, fun h ↦ hnot ⟨hx.1, h⟩⟩

/-- The positive sets of a family are closed under decreasing countable pseudointersections. -/
def PositivePCollection (𝒜 : Set (Set ℕ)) : Prop :=
  ∀ Q : ℕ → Set ℕ, Antitone Q → (∀ n, Positive 𝒜 (Q n)) →
    ∃ S : Set ℕ, Positive 𝒜 S ∧ ∀ n, S ⊆* Q n

/-- Maximality forces a positive pseudointersection of every decreasing positive sequence. -/
theorem positivePCollection_of_maximal {𝒜 : Set (Set ℕ)}
    (h𝒜 : IsMaximalAlmostDisjointFamily 𝒜) : PositivePCollection 𝒜 := by
  classical
  intro Q hQ hpos
  let F : Set (Set ℕ) := ⋂ n, support 𝒜 (Q n)
  have hFA : F ⊆ 𝒜 := fun A hA ↦ (mem_iInter.mp hA 0).1
  have hFinf : F.Infinite := by
    by_contra hFinf
    have hF : F.Finite := not_infinite.mp hFinf
    let T : ℕ → Set ℕ := fun n ↦ Q n \ ⋃₀ F
    have hTinf (n : ℕ) : (T n).Infinite :=
      (hpos n).infinite_sdiff_sUnion h𝒜.toIsAlmostDisjointFamily hF hFA
    have hT : Antitone T := fun i j hij ↦ diff_subset_diff_left (hQ hij)
    obtain ⟨P, hPT, hmeet⟩ := exists_almostSubset_meeting_infinite hT
      (K := fun _ => univ) (fun _ n => by simpa using hTinf n)
    have hPinf : P.Infinite := by simpa using hmeet 0
    obtain ⟨A, hA, hAP⟩ := h𝒜.meets_infinite P hPinf
    have hAF : A ∈ F := by
      apply mem_iInter.mpr
      intro n
      exact support_mono_almost ((hPT n).trans (almostSubset_of_subset diff_subset)) ⟨hA, hAP⟩
    apply hAP
    apply Set.Finite.subset (hPT 0)
    rintro x ⟨hxA, hxP⟩
    exact ⟨hxP, fun hxT ↦ hxT.2 (mem_sUnion.mpr ⟨A, hAF, hxA⟩)⟩
  let e : ℕ ↪ F := hFinf.natEmbedding F
  obtain ⟨S, hSQ, hmeet⟩ := exists_almostSubset_meeting_infinite hQ
    (K := fun k ↦ (e k).val) (fun k n ↦ (mem_iInter.mp (e k).property n).2)
  refine ⟨S, ?_, hSQ⟩
  apply (infinite_range_of_injective (f := fun k ↦ (e k).val)
    (Subtype.val_injective.comp e.injective)).mono
  rintro A ⟨k, rfl⟩
  exact ⟨hFA (e k).property, hmeet k⟩

/-- Removing finitely many almost-disjoint family members preserves positivity. -/
theorem Positive.sdiff_sUnion {𝒜 F : Set (Set ℕ)}
    (h𝒜 : IsAlmostDisjointFamily 𝒜) {S : Set ℕ} (hS : Positive 𝒜 S)
    (hF : F.Finite) (hFA : F ⊆ 𝒜) : Positive 𝒜 (S \ ⋃₀ F) := by
  apply (hS.diff hF).mono
  rintro A ⟨hAS, hnot⟩
  refine ⟨hAS.1, ?_⟩
  have hsmall := finite_inter_sUnion h𝒜 hF hFA hAS.1 hnot
  apply (hAS.2.diff hsmall).mono
  rintro x ⟨hx, hnot⟩
  exact ⟨hx.1, hx.2, fun h ↦ hnot ⟨hx.1, h⟩⟩

/-- A subfamily failing positivity can be made entirely unsupported on a positive subset. -/
theorem exists_positive_unsupported {𝒜 ℬ : Set (Set ℕ)}
    (h𝒜 : IsAlmostDisjointFamily 𝒜) (hBA : ℬ ⊆ 𝒜) {S : Set ℕ}
    (hS : Positive 𝒜 S) (hnot : ¬Positive ℬ S) :
    ∃ T ⊆ S, Positive 𝒜 T ∧ support ℬ T = ∅ := by
  let F := support ℬ S
  have hF : F.Finite := not_infinite.mp hnot
  refine ⟨S \ ⋃₀ F, diff_subset,
    hS.sdiff_sUnion h𝒜 hF (fun _ h ↦ hBA h.1), ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro A hA
  have hAF : A ∈ F := support_mono diff_subset hA
  apply hA.2
  have he : A ∩ (S \ ⋃₀ F) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxA, _, hx⟩
    exact hx (mem_sUnion.mpr ⟨A, hAF, hxA⟩)
  exact he ▸ finite_empty

/-- The positive pseudointersection can lie inside the sequence's first set. -/
theorem PositivePCollection.exists_subset_first {𝒜 : Set (Set ℕ)}
    (h𝒜 : PositivePCollection 𝒜) {Q : ℕ → Set ℕ} (hQ : Antitone Q)
    (hpos : ∀ n, Positive 𝒜 (Q n)) :
    ∃ S ⊆ Q 0, Positive 𝒜 S ∧ ∀ n, S ⊆* Q n := by
  obtain ⟨S, hS, hSQ⟩ := h𝒜 Q hQ hpos
  have hSinter : S ⊆* S ∩ Q 0 := by
    exact Set.Finite.subset (hSQ 0) (by rintro x ⟨hxS, hx⟩; exact ⟨hxS, fun h ↦ hx ⟨hxS, h⟩⟩)
  exact ⟨S ∩ Q 0, inter_subset_right, hS.mono_almost hSinter,
    fun n ↦ (almostSubset_of_subset inter_subset_left).trans (hSQ n)⟩

/-- Every ambient-positive subset of a fixed set is positive for the selected subfamily. -/
def Captures (𝒜 ℬ : Set (Set ℕ)) (T : Set ℕ) : Prop :=
  ∀ S ⊆ T, Positive 𝒜 S → Positive ℬ S

/-- A capturing property persists on smaller underlying sets. -/
theorem Captures.mono {𝒜 ℬ : Set (Set ℕ)} {S T : Set ℕ}
    (h : Captures 𝒜 ℬ T) (hST : S ⊆ T) : Captures 𝒜 ℬ S :=
  fun _ hU hpos ↦ h _ (hU.trans hST) hpos

/-- Every family captures itself on each set. -/
theorem captures_self (𝒜 : Set (Set ℕ)) (T : Set ℕ) : Captures 𝒜 𝒜 T :=
  fun _ _ h ↦ h

/-- One side of the partition according to membership of a natural number. -/
def piece (ℬ : Set (Set ℕ)) (n : ℕ) (b : Bool) : Set (Set ℕ) :=
  {A | A ∈ ℬ ∧ (if b then n ∈ A else n ∉ A)}

/-- Each partition piece is a subfamily. -/
theorem piece_subset (ℬ : Set (Set ℕ)) (n : ℕ) (b : Bool) : piece ℬ n b ⊆ ℬ :=
  fun _ h ↦ h.1

/-- The true side is the complement of the false side within the family. -/
theorem piece_true_eq_sdiff (ℬ : Set (Set ℕ)) (n : ℕ) :
    piece ℬ n true = ℬ \ piece ℬ n false := by
  ext A
  simp [piece]

/-- On a smaller positive set, a membership partition captures all positive tests on both sides. -/
theorem exists_capturing_split {𝒜 ℬ : Set (Set ℕ)}
    (h𝒜 : IsAlmostDisjointFamily 𝒜) (hP : PositivePCollection 𝒜)
    (hBA : ℬ ⊆ 𝒜) {S : Set ℕ} (hS : Positive 𝒜 S) (hcap : Captures 𝒜 ℬ S) :
    ∃ n T, T ⊆ S ∧ Positive 𝒜 T ∧ ∀ b, Captures 𝒜 (piece ℬ n b) T := by
  classical
  by_contra hnone
  let State := {T : Set ℕ // T ⊆ S ∧ Positive 𝒜 T}
  have hbad (n : ℕ) (t : State) :
      ∃ b Y, Y ⊆ t.val ∧ Positive 𝒜 Y ∧ ¬Positive (piece ℬ n b) Y := by
    by_contra h
    apply hnone
    refine ⟨n, t.val, t.property.1, t.property.2, ?_⟩
    intro b Y hY hpos
    by_contra hn
    exact h ⟨b, Y, hY, hpos, hn⟩
  have hstep (n : ℕ) (t : State) : ∃ b, ∃ u : State,
      u.val ⊆ t.val ∧ support (piece ℬ n b) u.val = ∅ := by
    obtain ⟨b, Y, hY, hpos, hn⟩ := hbad n t
    obtain ⟨U, hUY, hU, hempty⟩ := exists_positive_unsupported h𝒜
      ((piece_subset ℬ n b).trans hBA) hpos hn
    exact ⟨b, ⟨U, (hUY.trans hY).trans t.property.1, hU⟩, hUY.trans hY, hempty⟩
  choose bit next hsub hempty using hstep
  let t : ℕ → State := Nat.rec ⟨S, subset_rfl, hS⟩ fun n u ↦ next n u
  have hanti : Antitone (fun n ↦ (t n).val) :=
    antitone_nat_of_succ_le fun n ↦ hsub n (t n)
  obtain ⟨Q, hQfirst, hQ, hQt⟩ := hP.exists_subset_first hanti
    (fun n ↦ (t n).property.2)
  have hQS : Q ⊆ S := hQfirst
  have hB := hcap Q hQS hQ
  obtain ⟨A, hA, C, hC, hAC⟩ := hB.nontrivial
  have hsmall := h𝒜.finite_inter (hBA hA.1) (hBA hC.1) hAC
  obtain ⟨n, hnA, hnAC⟩ := ((h𝒜.infinite_members A (hBA hA.1)).diff hsmall).nonempty
  have hnC : n ∉ C := fun h ↦ hnAC ⟨hnA, h⟩
  have hNo (Z : Set ℕ) (hZ : Z ∈ support (piece ℬ n (bit n (t n))) Q) : False := by
    have hZ' := support_mono_almost (hQt (n + 1)) hZ
    have he : support (piece ℬ n (bit n (t n))) (t (n + 1)).val = ∅ := hempty n (t n)
    rw [he] at hZ'
    exact hZ'
  cases hb : bit n (t n) with
  | false => exact hNo C ⟨by simp [piece, hb, hC.1, hnC], hC.2⟩
  | true => exact hNo A ⟨by simp [piece, hb, hA.1, hnA], hA.2⟩

/-- Enlarging the family preserves support. -/
theorem support_family_mono {𝒜 ℬ : Set (Set ℕ)} (h : 𝒜 ⊆ ℬ) (S : Set ℕ) :
    support 𝒜 S ⊆ support ℬ S := fun _ hA ↦ ⟨h hA.1, hA.2⟩

/-- Enlarging the family preserves positivity. -/
theorem Positive.family_mono {𝒜 ℬ : Set (Set ℕ)} {S : Set ℕ}
    (hS : Positive 𝒜 S) (h : 𝒜 ⊆ ℬ) : Positive ℬ S :=
  hS.mono (support_family_mono h S)

/-- A capturing property persists on an almost contained underlying set. -/
theorem Captures.mono_almost {𝒜 ℬ : Set (Set ℕ)} {S T : Set ℕ}
    (h : Captures 𝒜 ℬ T) (hST : S ⊆* T) : Captures 𝒜 ℬ S := by
  intro U hUS hU
  have hu : U ⊆* U ∩ T := by
    exact Set.Finite.subset hST (by rintro x ⟨hx, hn⟩; exact ⟨hUS hx, fun ht ↦ hn ⟨hx, ht⟩⟩)
  exact (h (U ∩ T) inter_subset_right (hU.mono_almost hu)).mono_almost
    (almostSubset_of_subset inter_subset_left)

/-- An infinite maximal almost-disjoint family has disjoint capturing subfamilies. -/
theorem exists_disjoint_capturing_slices {𝒜 : Set (Set ℕ)}
    (h𝒜 : IsMaximalAlmostDisjointFamily 𝒜) (hInf : 𝒜.Infinite) :
    ∃ Y : Set ℕ, Positive 𝒜 Y ∧ ∃ C : ℕ → Set (Set ℕ),
      (∀ n, C n ⊆ 𝒜) ∧ Pairwise (fun m n ↦ Disjoint (C m) (C n)) ∧
      ∀ n, Captures 𝒜 (C n) Y := by
  classical
  let State := {p : Set (Set ℕ) × Set ℕ //
    p.1 ⊆ 𝒜 ∧ Positive 𝒜 p.2 ∧ Captures 𝒜 p.1 p.2}
  have hP := positivePCollection_of_maximal h𝒜
  have hstep (s : State) : ∃ u : State,
      u.val.1 ⊆ s.val.1 ∧ u.val.2 ⊆ s.val.2 ∧
      Captures 𝒜 (s.val.1 \ u.val.1) u.val.2 := by
    obtain ⟨n, T, hT, hp, hc⟩ := exists_capturing_split h𝒜.toIsAlmostDisjointFamily
      hP s.property.1 s.property.2.1 s.property.2.2
    refine ⟨⟨(piece s.val.1 n false, T),
      (piece_subset _ _ _).trans s.property.1, hp, hc false⟩,
      piece_subset _ _ _, hT, ?_⟩
    simpa only [piece_true_eq_sdiff] using hc true
  choose next hB hY hc using hstep
  let s : ℕ → State := Nat.rec
    ⟨(𝒜, univ), subset_rfl, positive_univ h𝒜.toIsAlmostDisjointFamily hInf,
      captures_self _ _⟩ fun _ u ↦ next u
  have hBA : Antitone (fun n ↦ (s n).val.1) :=
    antitone_nat_of_succ_le fun n ↦ hB (s n)
  have hYA : Antitone (fun n ↦ (s n).val.2) :=
    antitone_nat_of_succ_le fun n ↦ hY (s n)
  obtain ⟨Y, hpos, hsub⟩ := hP (fun n ↦ (s n).val.2) hYA
    (fun n ↦ (s n).property.2.1)
  let C : ℕ → Set (Set ℕ) := fun n ↦ (s n).val.1 \ (s (n + 1)).val.1
  refine ⟨Y, hpos, C, fun n ↦ diff_subset.trans (s n).property.1, ?_, ?_⟩
  · intro m n hmn
    apply disjoint_left.mpr
    rintro A hAm hAn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hAm.2 (hBA (Nat.succ_le_of_lt h) hAn.1)
    · exact hAn.2 (hBA (Nat.succ_le_of_lt h) hAm.1)
  · intro n
    exact (hc (s n)).mono_almost (hsub (n + 1))

/-- Label a family by disjoint subfamilies, sending the unused members to zero. -/
def sliceLabel (C : ℕ → Set (Set ℕ)) (A : Set ℕ) : ℕ := by
  classical
  exact if h : ∃ n, A ∈ C n then h.choose else 0

/-- A member of a disjoint slice receives that slice's label. -/
theorem sliceLabel_eq {C : ℕ → Set (Set ℕ)}
    (hC : Pairwise (fun m n ↦ Disjoint (C m) (C n)))
    {A : Set ℕ} {n : ℕ} (hA : A ∈ C n) : sliceLabel C A = n := by
  classical
  have hex : ∃ k, A ∈ C k := ⟨n, hA⟩
  rw [sliceLabel, dif_pos hex]
  by_contra hn
  exact disjoint_left.mp (hC hn) hex.choose_spec hA

/-- A positive restriction admits countably many labelled slices, each capturing all positives. -/
theorem exists_slicing {𝒜 : Set (Set ℕ)}
    (h𝒜 : IsMaximalAlmostDisjointFamily 𝒜) (hInf : 𝒜.Infinite) :
    ∃ Y : Set ℕ, Positive 𝒜 Y ∧ ∃ L : Set ℕ → ℕ,
      ∀ n, Captures 𝒜 {A | A ∈ 𝒜 ∧ L A = n} Y := by
  obtain ⟨Y, hY, C, hCA, hd, hc⟩ := exists_disjoint_capturing_slices h𝒜 hInf
  refine ⟨Y, hY, sliceLabel C, ?_⟩
  intro n S hS hpos
  exact (hc n S hS hpos).family_mono
    (fun A hA ↦ ⟨hCA n hA, sliceLabel_eq hd hA⟩)

/-- For MAD families the two notions of positivity agree. -/
theorem positive_iff {A : Set (Set ℕ)} (ha : MAD A) (s : Set ℕ) :
    Positive A s ↔ ¬ InIdeal A s := by
  constructor
  · rintro hp ⟨F,hf,hfa,hm⟩
    have h := hp.infinite_sdiff_sUnion (ad_iff.mpr ha.1.2) hf hfa
    exact h (by simpa only [sUnion_eq_biUnion] using! hm)
  · intro hn
    by_contra hp
    apply hn
    refine ⟨support A s, not_infinite.mp hp, support_subset A s, ?_⟩
    simpa only [sUnion_eq_biUnion] using almostSubset_sUnion_support (mad_iff.mp ha).2 s

end
end MADSlicing
end InfinitaryCombinatorics.TBE

namespace InfinitaryCombinatorics.MADTheory
open Set TBE TBE.MADSlicing

theorem slicing {A : Set (Set ℕ)} (ha : MAD A) :
    ∃ Y, ¬ InIdeal A Y ∧ ∃ L : Set ℕ → ℕ, ∀ n : ℕ, ∀ S ⊆ Y, ¬ InIdeal A S →
      {a ∈ A | L a = n ∧ (a ∩ S).Infinite}.Infinite := by
  obtain ⟨Y,hY,L,hL⟩ := exists_slicing (TBE.mad_iff.mp ha).2 ha.1.1
  refine ⟨Y,(positive_iff ha Y).mp hY,L,fun n S hs hp => ?_⟩
  apply (hL n S hs ((positive_iff ha S).mpr hp)).mono
  exact fun _ h => ⟨h.1.1,h.1.2,h.2⟩

end InfinitaryCombinatorics.MADTheory
