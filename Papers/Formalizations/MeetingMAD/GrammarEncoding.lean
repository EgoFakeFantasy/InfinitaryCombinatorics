import Formalizations.MeetingMAD.GrammarIdeal
import Formalizations.MeetingMAD.SquareIdeal

namespace Formalizations.MeetingMAD

open Set

/-- Order-preserving injection of an initial numerical pool into a
sufficiently large finite pool, extended monotonically to all ℕ. -/
theorem ordered_range_embedding (N : ℕ) (P : Finset ℕ) (hN : N ≤ P.card) :
    ∃ f : ℕ ↪ ℕ, StrictMono f ∧ ∀ x ∈ Finset.range N, f x ∈ P := by
  classical
  let e := P.orderEmbOfFin rfl
  let g : ℕ → ℕ := fun x => if h : x < P.card then e ⟨x,h⟩ else P.sup id + x
  have hg : StrictMono g := by
    intro x y hxy
    by_cases hy : y < P.card
    · have hx : x < P.card := hxy.trans hy
      simp only [g,dite_eq_left hx,dite_eq_left hy]
      exact e.strictMono hxy
    · by_cases hx : x < P.card
      · simp only [g,dite_eq_left hx,dite_eq_right hy]
        have hle : e ⟨x,hx⟩ ≤ P.sup id := Finset.le_sup (f := id) (P.orderEmbOfFin_mem rfl ⟨x,hx⟩)
        omega
      · simp only [g,dite_eq_right hx,dite_eq_right hy]
        omega
  refine ⟨⟨g,hg.injective⟩,hg,fun x hx => ?_⟩
  have h : x < P.card := (Finset.mem_range.mp hx).trans_le hN
  change g x ∈ P
  simp only [g,dite_eq_left h]
  exact P.orderEmbOfFin_mem rfl ⟨x,h⟩

theorem InitialPart.map_ordered {A B : Finset ℕ} (h : InitialPart A B)
    {f : ℕ ↪ ℕ} (hf : StrictMono f) : InitialPart (A.map f) (B.map f) := by
  refine ⟨Finset.map_subset_map.mpr h.1,?_⟩
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨hyb,hya⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hyb
  apply hf
  apply h.2 a ha b
  exact Finset.mem_sdiff.mpr ⟨hb,fun h => hya (Finset.mem_map.mpr ⟨b,h,rfl⟩)⟩

theorem InitialPart.nested {A B C : Finset ℕ} (hA : InitialPart A C)
    (hB : InitialPart B C) (hle : A.card ≤ B.card) : InitialPart A B := by
  have hsub : A ⊆ B := by
    by_contra! hnot
    obtain ⟨a,ha,haB⟩ := Finset.not_subset.mp hnot
    have hBA : B ⊆ A.erase a := by
      intro b hb
      have hba : b < a := hB.2 b hb a (Finset.mem_sdiff.mpr ⟨hA.1 ha,haB⟩)
      refine Finset.mem_erase.mpr ⟨hba.ne,?_⟩
      by_contra hbn
      exact (not_lt_of_ge hba.le) (hA.2 a ha b (Finset.mem_sdiff.mpr ⟨hB.1 hb,hbn⟩))
    have hc := Finset.card_le_card hBA
    have hca := Finset.card_erase_add_one ha
    omega
  exact ⟨hsub,fun x hx y hy => hA.2 x hx y
    (Finset.mem_sdiff.mpr ⟨hB.1 (Finset.mem_sdiff.mp hy).1,(Finset.mem_sdiff.mp hy).2⟩)⟩

theorem partAt_ofFn {n : ℕ} (p : Fin n → Finset ℕ) (i : ℕ) (hi : i < n) :
    partAt (List.ofFn p) i = p ⟨i,hi⟩ := by
  simp [partAt,hi]

theorem PartsSizes.of_at {ks : List ℕ} {A : BoxTuple}
    (hlen : ks.length = A.length) (h : ∀ i < ks.length, (partAt A i).card = natAt ks i) :
    PartsSizes ks A := by
  induction ks generalizing A with
  | nil => cases A <;> simp [PartsSizes] at *
  | cons k ks ih =>
    cases A with
    | nil => simp at hlen
    | cons X A => exact ⟨h 0 (by simp),ih (by simpa using hlen) (fun i hi => h (i+1) (by simpa using hi))⟩

theorem PartsSubset.of_at {A B : BoxTuple} (hlen : A.length = B.length)
    (h : ∀ i < A.length, partAt A i ⊆ partAt B i) : PartsSubset A B := by
  induction A generalizing B with
  | nil => cases B <;> simp [PartsSubset] at *
  | cons X A ih =>
    cases B with
    | nil => simp at hlen
    | cons Y B => exact ⟨h 0 (by simp),ih (by simpa using hlen) (fun i hi => h (i+1) (by simpa using hi))⟩

theorem PrefixMatch.of_at {A B : BoxTuple} (hlen : A.length ≤ B.length)
    (h : ∀ i < A.length, InitialPart (partAt A i) (partAt B i)) : PrefixMatch A B := by
  induction A generalizing B with
  | nil => simp [PrefixMatch]
  | cons X A ih =>
    cases B with
    | nil => simp at hlen
    | cons Y B => exact ⟨h 0 (by simp),ih (by simpa using hlen) (fun i hi => h (i+1) (by simpa using hi))⟩

theorem PartsSubset.of_at_le {A B : BoxTuple} (hlen : A.length = B.length)
    (h : ∀ i < A.length, partAt A i ⊆ partAt B i) : PartsSubset A B := PartsSubset.of_at hlen h

theorem squareDomain_parts {n : ℕ} {A : BoxTuple} (hA : A ∈ SquareDomain n) :
    PartsSizes (List.replicate n n) A := by
  apply (partsSizes_replicate_iff _ _ _).2
  exact ⟨hA.1,fun X hX => (hA.2 X hX).1⟩

theorem partAt_square_subset {n : ℕ} {A : BoxTuple} (hA : A ∈ SquareDomain n)
    (i : ℕ) (hi : i < n) : partAt A i ⊆ Finset.range (2*n) := by
  have hi' : i < A.length := by rw [hA.1]; exact hi
  apply (hA.2 _ ?_).2
  unfold partAt
  rw [List.getElem?_eq_getElem hi']
  exact List.getElem_mem _

theorem partAt_square_card {n : ℕ} {A : BoxTuple} (hA : A ∈ SquareDomain n)
    (i : ℕ) (hi : i < n) : (partAt A i).card = n := by
  have hi' : i < A.length := by rw [hA.1]; exact hi
  unfold partAt
  rw [List.getElem?_eq_getElem hi']
  exact (hA.2 _ (List.getElem_mem _)).1

theorem projectedPools_at {lo hi : List ℕ} {P : BoxTuple} (hle : SignatureLE lo hi)
    (hP : Fits hi P) (i : ℕ) (h : i < lo.length) :
    partAt (projectedPools lo hi P) i =
    takePart (partAt P i) (natAt lo i + ((partAt P i).card - natAt hi i)) := by
  induction i generalizing lo hi P with
  | zero =>
    cases lo with
    | nil => simp at h
    | cons r lo =>
      cases hi with
      | nil => exact False.elim hle
      | cons s hi => cases P with
        | nil => exact False.elim hP
        | cons X P => rfl
  | succ i ih =>
    cases lo with
    | nil => simp at h
    | cons r lo =>
      cases hi with
      | nil => exact False.elim hle
      | cons s hi => cases P with
        | nil => exact False.elim hP
        | cons X P => exact ih hle.2 hP.2 (by simpa using h)

theorem takePart_subset_takePart (P : Finset ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.card) :
    takePart P a ⊆ takePart P b :=
  (InitialPart.nested (takePart_spec P a (hab.trans hb)).1 (takePart_spec P b hb).1
    (by rw [(takePart_spec P a (hab.trans hb)).2,(takePart_spec P b hb).2]; exact hab)).1

end Formalizations.MeetingMAD